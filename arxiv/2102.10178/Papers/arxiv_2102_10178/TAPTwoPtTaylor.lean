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
public import Papers.arxiv_2102_10178.PolyBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2102_10178.CavityBounds
import Papers.arxiv_2102_10178.CorrelationDecayThreePt
import Papers.arxiv_2102_10178.CorrelationDecayTwoPt
import Papers.arxiv_2102_10178.DerivBounds
import Papers.arxiv_2102_10178.Derivatives
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Pair-Bond Derivatives and Taylor Remainder Terms for Two-Point TAP

Single-bond differentiation identities, integral Taylor remainder formulas, Gaussian moment
decoupling helpers, and the diagonal ($k = j$) and third-order integral-remainder ($T_3, T_4$)
$L^2$ bounds for the Sherrington–Kirkpatrick (SK) two-point correlation TAP expansion at
$0 \le t < \log 2$ under standard Lean axioms.

## Main declarations

- **Unconditioned bond derivative of $m_{kj}$**:
  `Papers.arxiv_2102_10178.hasDerivAt_skTwoPt_bondUpdate_pair`,
  `Papers.arxiv_2102_10178.skTwoPtBondDeriv`,
  `Papers.arxiv_2102_10178.skTapCoeffDeriv`,
  `Papers.arxiv_2102_10178.hasDerivAt_tapCoeff_bondUpdate`.
- **Diagonal and third-order integral-remainder $L^2$ bounds**:
  `Papers.arxiv_2102_10178.term_diag_j_sq_integral_le`,
  `Papers.arxiv_2102_10178.term_T3_T4_sq_integral_le`.

## Source correspondence

In `main.tex` (`arXiv:2102.10178`):
- Section 5 (`eq:defZk`, `eq:TAP2pf1`, lines 658–709):
  `hasDerivAt_skTwoPt_bondUpdate_pair`, `term_diag_j_sq_integral_le`, and
  `term_T3_T4_sq_integral_le`.
-/

public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section PairBondDerivativeAndCalculus

/-- Exact single-bond derivative of $m_{kj}$ with respect to $g_{ik}$ (`i ≠ k`, all `j`):
$$\partial_{ik} m_{kj} = (1 - m_k^2) m_{ij} - 2 m_i m_k m_{kj} - m_{ik} m_{jk} - m_k m_{ijk}.$$ -/
theorem hasDerivAt_skTwoPt_bondUpdate_pair {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i k : Fin N} (hik : i ≠ k)
    (τ : Fin N → Bool) (j : Fin N) (y : ℝ) :
    HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ k j)
      ((1 - skMag (skBondUpdate g i k y) h ∅ ∅ τ k ^ 2) *
          skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ i j -
        2 * skMag (skBondUpdate g i k y) h ∅ ∅ τ i *
          skMag (skBondUpdate g i k y) h ∅ ∅ τ k *
          skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ k j -
        skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ i k *
          skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ j k -
        skMag (skBondUpdate g i k y) h ∅ ∅ τ k *
          skThreePt (skBondUpdate g i k y) h ∅ ∅ τ i j k) y := by
  let _ := hsym; let gy := skBondUpdate g i k y
  have hd_prod := hasDerivAt_skExpect_bondUpdate_active (A := ∅) (B := ∅) g h hik
    (Or.inl ⟨by simp, by simp⟩) τ (fun σ ↦ isingSpin (σ k) * isingSpin (σ j)) y
  have hdk := hasDerivAt_skMag_bondUpdate (A := ∅) (B := ∅) g h hik (by simp) (by simp) τ k y
  have hdj := hasDerivAt_skMag_bondUpdate (A := ∅) (B := ∅) g h hik (by simp) (by simp) τ j y
  have hd : HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ k j) _ y :=
    (hd_prod.sub (hdk.mul hdj)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' ↦ skTwoPt_def _ h ∅ ∅ τ k j)
  refine hd.congr_deriv ?_
  have hspin : skExpect gy h ∅ ∅ τ
      (fun σ ↦ isingSpin (σ k) * isingSpin (σ j) * isingSpin (σ i) * isingSpin (σ k)) =
      skExpect gy h ∅ ∅ τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ j)) :=
    skExpect_congr_fun gy h ∅ ∅ τ fun σ _ ↦ by
      have hk2 : isingSpin (σ k) ^ 2 = 1 := isingSpin_sq (σ k)
      linear_combination isingSpin (σ i) * isingSpin (σ j) * hk2
  have hE (a b : Fin N) : skExpect gy h ∅ ∅ τ (fun σ ↦ isingSpin (σ a) * isingSpin (σ b)) =
      skTwoPt gy h ∅ ∅ τ a b + skMag gy h ∅ ∅ τ a * skMag gy h ∅ ∅ τ b := by
    rw [skTwoPt_def]; ring
  rw [hspin, hE i j, hE k j, hE i k, skTwoPt_self, skThreePt_self_snd_thd,
    skThreePt_symm_snd_thd gy h ∅ ∅ τ i k j, skTwoPt_symm gy h ∅ ∅ τ k i,
    skTwoPt_symm gy h ∅ ∅ τ k j]
  dsimp only [gy]; ring

private theorem pdbM {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool) (a : Fin N) :
    PolyDerivBounded (fun g ↦ skMag g h A B τ a) := polyDerivBounded_skMag h A B τ a

private theorem pdb2 {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool) (a b : Fin N) :
    PolyDerivBounded (fun g ↦ skTwoPt g h A B τ a b) := polyDerivBounded_skTwoPt h A B τ a b

private theorem pdb3 {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool) (a b c : Fin N) :
    PolyDerivBounded (fun g ↦ skThreePt g h A B τ a b c) :=
  polyDerivBounded_skThreePt h A B τ a b c

/-- Existence of two distinct indices in `Fin N` implies `(0 : ℝ) < N`. -/
lemma nat_pos_of_ne_tb {N : ℕ} {i j : Fin N} (hij : i ≠ j) : (0 : ℝ) < N := by
  have : 2 ≤ N := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)
  exact_mod_cast (by omega : 0 < N)

/-- Pointwise bound `f k ≤ B` (`0 ≤ B`) over `s : Finset (Fin N)` implies `∑ k ∈ s, f k ≤ N * B`. -/
lemma finset_sum_le_nat_mul {N : ℕ} (s : Finset (Fin N)) {f : Fin N → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ k ∈ s, f k ≤ B) : ∑ k ∈ s, f k ≤ (N : ℝ) * B := by
  have hcard : (s.card : ℝ) ≤ N := by
    exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
  exact (Finset.sum_le_sum hf).trans (by simpa using mul_le_mul_of_nonneg_right hcard hB)

/-- Updating the constant variance profile `fun _ ↦ t` at a single bond by `r ∈ [0, t]` stays in
`Set.Icc 0 t`. -/
lemma update_const_mem_Icc {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (e : SKBond N)
    {r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) (e' : SKBond N) :
    Function.update (fun _ : SKBond N ↦ t) e r e' ∈ Set.Icc (0 : ℝ) t := by
  by_cases he : e' = e <;> simp [he, ht, hr0, hrt]

private lemma integrable_of_cont_bounded_tb {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

/-- Even coordinate powers `(w e) ^ (2 * n)` multiplied by a continuous bounded function are
integrable under `skStdMeasure N`. -/
lemma integrable_eval_pow_mul_of_bounded {N : ℕ} (e : SKBond N) (n : ℕ)
    {F : (SKBond N → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hbd : ∀ w, |F w| ≤ M) :
    Integrable (fun w ↦ (w e) ^ (2 * n) * F w) (skStdMeasure N) := by
  refine integrable_of_abs_le_const_add_norm_pow
    (((continuous_apply e).pow (2 * n)).mul hF).measurable.aestronglyMeasurable
    M (2 * n) fun w ↦ ?_
  have hwe : |w e| ≤ 1 + ‖w‖ := by
    have := norm_le_pi_norm w e; rw [Real.norm_eq_abs] at this; linarith
  rw [abs_mul, abs_pow, mul_comm M]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hwe (2 * n)) (hbd w)
    (abs_nonneg _) (by positivity)

private lemma integral_add4_le {N : ℕ} {f₁ f₂ f₃ f₄ : (SKBond N → ℝ) → ℝ}
    (h₁ : Integrable f₁ (skStdMeasure N)) (h₂ : Integrable f₂ (skStdMeasure N))
    (h₃ : Integrable f₃ (skStdMeasure N)) (h₄ : Integrable f₄ (skStdMeasure N))
    {b₁ b₂ b₃ b₄ : ℝ} (hb₁ : ∫ w, f₁ w ∂skStdMeasure N ≤ b₁)
    (hb₂ : ∫ w, f₂ w ∂skStdMeasure N ≤ b₂) (hb₃ : ∫ w, f₃ w ∂skStdMeasure N ≤ b₃)
    (hb₄ : ∫ w, f₄ w ∂skStdMeasure N ≤ b₄) :
    ∫ w, (f₁ w + f₂ w + f₃ w + f₄ w) ∂skStdMeasure N ≤ b₁ + b₂ + b₃ + b₄ := by
  rw [integral_add ((h₁.fun_add h₂).fun_add h₃) h₄, integral_add (h₁.fun_add h₂) h₃,
    integral_add h₁ h₂]
  linarith

private lemma pow4_sum_four_le {a b c d : ℝ} :
    (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  have h2 (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have h4 : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    nlinarith [h2 (a + b) (c + d), h2 a b, h2 c d]
  have hp := pow_le_pow_left₀ (sq_nonneg (a + b + c + d)) h4 2
  nlinarith [hp, sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_nonneg ((a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2))]

/-- First-order fundamental theorem of calculus on `[0, 1]` rescaled to `[0, y]`:
$\varphi(y) - \varphi(0) = y \int_0^1 \varphi'(s y)\, ds$. -/
lemma taylor_one_integral {φ φ' : ℝ → ℝ}
    (hφ : ∀ z, HasDerivAt φ (φ' z) z) (hφ' : Continuous φ') (y : ℝ) :
    φ y - φ 0 = y * ∫ s in (0 : ℝ)..1, φ' (s * y) := by
  have hd (s : ℝ) (_ : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s' ↦ φ (s' * y)) (y * φ' (s * y)) s :=
    (HasDerivAt.comp s (hφ (s * y)) (hasDerivAt_mul_const y)).congr_deriv (mul_comm _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (hφ'.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa only [one_mul, zero_mul] using hftc.symm

/-- Second-order Taylor expansion with integral remainder on `[0, y]`:
$\varphi(y) - \varphi(0) - y \varphi'(0) = y^2 \int_0^1 (1 - s) \varphi''(s y)\, ds$. -/
lemma taylor_two_integral {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (y : ℝ) :
    φ y - φ 0 - y * deriv φ 0 =
      y ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * deriv (deriv φ) (s * y) := by
  have hφ1 : ContDiff ℝ 1 (deriv φ) := hφ.deriv' (n := 1)
  let G : ℝ → ℝ := fun s ↦ φ (s * y) + (1 - s) * y * deriv φ (s * y)
  have hd (s : ℝ) (_ : s ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt G (y ^ 2 * ((1 - s) * deriv (deriv φ) (s * y))) s := by
    have h1_0 := HasDerivAt.comp s ((hφ.differentiable two_ne_zero (s * y)).hasDerivAt)
      (hasDerivAt_mul_const y)
    have h1 : HasDerivAt (fun s' ↦ φ (s' * y)) (y * deriv φ (s * y)) s :=
      h1_0.congr_deriv (mul_comm _ _)
    have h2a : HasDerivAt (fun s' ↦ (1 - s') * y) (-y) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).mul_const y
    have h2b_0 := HasDerivAt.comp s ((hφ1.differentiable one_ne_zero (s * y)).hasDerivAt)
      (hasDerivAt_mul_const y)
    have h2b : HasDerivAt (fun s' ↦ deriv φ (s' * y)) (y * deriv (deriv φ) (s * y)) s :=
      h2b_0.congr_deriv (mul_comm _ _)
    exact (h1.add (h2a.mul h2b)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul ((continuous_const.sub continuous_id).mul
      ((hφ1.deriv' (n := 0)).continuous.comp
        (continuous_id.mul continuous_const)))).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hG : G 1 - G 0 = φ y - φ 0 - y * deriv φ 0 := by
    dsimp [G]; simp only [one_mul, zero_mul, sub_self, add_zero]; ring
  linarith

private lemma abs_sub_le_mul_of_hasDerivAt {φ φ' : ℝ → ℝ}
    (hφ : ∀ z, HasDerivAt φ (φ' z) z) (hφ' : Continuous φ')
    {M : ℝ} (hbd : ∀ z, |φ' z| ≤ M) (y : ℝ) : |φ y - φ 0| ≤ M * |y| := by
  rw [taylor_one_integral hφ hφ' y, abs_mul]
  have hint_abs := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one
      ((hφ'.comp (continuous_id.mul continuous_const)).abs.intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume)) fun s _ ↦ hbd (s * y))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_abs
  exact (mul_le_mul_of_nonneg_left hint_abs (abs_nonneg y)).trans_eq (mul_comm _ _)

private lemma sq_intervalIntegral_le_integral_sq {c f : ℝ → ℝ}
    (hc : Continuous c) (hf : Continuous f)
    (hcbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |c s| ≤ 1) :
    (∫ s in (0 : ℝ)..1, c s * f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, f s ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ c s * f s; let m : ℝ := ∫ s in (0 : ℝ)..1, g s
  have hg : Continuous g := hc.mul hf
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, (g s - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  have h2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume 0 1 := (hg.pow 2).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun s ↦ 2 * m * g s) volume 0 1 :=
    (continuous_const.mul hg).intervalIntegrable 0 1
  have h4 : IntervalIntegrable (fun _ : ℝ ↦ m ^ 2) volume 0 1 :=
    intervalIntegrable_const (μ := volume)
  have hexp : ∫ s in (0 : ℝ)..1, (g s - m) ^ 2 = (∫ s in (0 : ℝ)..1, g s ^ 2) - m ^ 2 := by
    rw [show (fun s ↦ (g s - m) ^ 2) = fun s ↦ g s ^ 2 - (2 * m * g s - m ^ 2) from
      funext fun s ↦ by ring, intervalIntegral.integral_sub h2 (h3.sub h4),
      intervalIntegral.integral_sub h3 h4, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]; ring
  refine (by linarith [hnn, hexp] : m ^ 2 ≤ _).trans
    (intervalIntegral.integral_mono_on zero_le_one h2 ((hf.pow 2).intervalIntegrable 0 1)
      fun s hs ↦ ?_)
  have hcs : c s ^ 2 ≤ 1 := by have := abs_le.mp (hcbd s hs); nlinarith
  dsimp [g]; rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg (f s)) hcs

private lemma continuous_intervalIntegral_of_bounded {N : ℕ}
    {F : (SKBond N → ℝ) → ℝ → ℝ} (hF : Continuous (fun p : (SKBond N → ℝ) × ℝ ↦ F p.1 p.2))
    {M : ℝ} (hbd : ∀ w, ∀ s ∈ Set.Ioc (0 : ℝ) 1, |F w s| ≤ M) :
    Continuous (fun w ↦ ∫ s in (0 : ℝ)..1, F w s) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact continuous_of_dominated (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (bound := fun _ ↦ M)
    (fun w ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun w ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hbd w s hs)
    (integrable_const M)
    (ae_of_all _ fun s ↦ hF.comp (continuous_id.prodMk continuous_const))

private lemma abs_intervalIntegral_le_of_bounded {F : ℝ → ℝ} (hF : Continuous F)
    {M : ℝ} (hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |F s| ≤ M) :
    |∫ s in (0 : ℝ)..1, F s| ≤ M := by
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (hF.abs.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)) hbd
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hm
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hm

/-- Cauchy–Schwarz bound $\int f g\, d\mu \le \sqrt{A B}$ deduced from $\int f^2 \le A$ and
$\int g^2 \le B$ with $A, B > 0$. -/
lemma integral_mul_le_sqrt_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIf : ∫ x, f x ^ 2 ∂μ ≤ A) (hIg : ∫ x, g x ^ 2 ∂μ ≤ B) :
    ∫ x, f x * g x ∂μ ≤ √(A * B) := by
  let sA : ℝ := √A; let sB : ℝ := √B; let c : ℝ := sB / sA
  have hsA : 0 < sA := Real.sqrt_pos.mpr hA; have hsB : 0 < sB := Real.sqrt_pos.mpr hB
  have hc_pos : 0 < c := div_pos hsB hsA
  have him := integral_mono hfg
    (((hf2.const_mul c).fun_add (hg2.const_mul c⁻¹)).const_mul (1 / 2)) fun x ↦ by
    have hid : c * f x ^ 2 + c⁻¹ * g x ^ 2 - 2 * (f x * g x) =
        (sB * f x - sA * g x) ^ 2 / (sA * sB) := by dsimp [c]; field_simp [hsA.ne', hsB.ne']; ring
    have hnn : 0 ≤ (sB * f x - sA * g x) ^ 2 / (sA * sB) :=
      div_nonneg (sq_nonneg _) (mul_pos hsA hsB).le
    linarith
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
  calc ∫ x, f x * g x ∂μ
      ≤ (1 / 2 : ℝ) * (c * ∫ x, f x ^ 2 ∂μ + c⁻¹ * ∫ x, g x ^ 2 ∂μ) := him
    _ ≤ (1 / 2 : ℝ) * (c * A + c⁻¹ * B) := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hIf hc_pos.le)
        (mul_le_mul_of_nonneg_left hIg (inv_nonneg.mpr hc_pos.le))) (by positivity)
    _ = √(A * B) := by rw [hcA, hciB]; ring

/-- Factorization of $\mathbb{E}[(w_e)^{2n} F(w)]$ under `skStdMeasure N` when `F` is invariant
under updating coordinate `e`. -/
lemma integral_eval_pow_mul_of_indep {N : ℕ} (e : SKBond N) (n : ℕ)
    {F : (SKBond N → ℝ) → ℝ} (hF_indep : ∀ w y, F (Function.update w e y) = F w)
    (hpow_int : Integrable (fun w ↦ (w e) ^ (2 * n) * F w) (skStdMeasure N)) :
    ∫ w, (w e) ^ (2 * n) * F w ∂skStdMeasure N =
      (Nat.doubleFactorial (2 * n - 1) : ℝ) * ∫ w, F w ∂skStdMeasure N := by
  let μ : SKBond N → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hstd : skStdMeasure N = Measure.pi μ := rfl
  have hswap := TauCeti.integral_integral_update_pi μ e (hstd ▸ hpow_int)
  have hinner (w : SKBond N → ℝ) :
      ∫ y : ℝ, Function.update w e y e ^ (2 * n) * F (Function.update w e y) ∂μ e =
        (Nat.doubleFactorial (2 * n - 1) : ℝ) * F w := by
    simp_rw [Function.update_self, hF_indep w, mul_comm _ (F w), integral_const_mul]
    have hm : ∫ y : ℝ, y ^ (2 * n) ∂gaussianReal 0 1 =
        (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 n
    dsimp [μ]; rw [hm, mul_comm]
  rw [hstd, ← hswap]; simp_rw [hinner, integral_const_mul]

/-- Pointwise identity $(g_{ik})^{2n} = (t / N)^n w_{ik}^{2n}$ for `k ≠ i` and `0 ≤ t`. -/
lemma skScaledMatrix_entry_pow_eq {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {i k : Fin N} (hki : k ≠ i) (n : ℕ) (w : SKBond N → ℝ) :
    (skScaledMatrix (fun _ ↦ t) w i k) ^ (2 * n) =
      (t / N) ^ n * (w (skBondOfNe hki)) ^ (2 * n) := by
  rw [skScaledMatrix_def, skSymMatrix_skBondOfNe _ hki, mul_pow, pow_mul (√(t / N)) 2 n,
    Real.sq_sqrt (div_nonneg ht (Nat.cast_nonneg N))]

/-- Even Gaussian moment $\mathbb{E}[g_{ik}^{2n}] = (t / N)^n (2n - 1)!!$ for `k ≠ i`. -/
lemma skScaledMatrix_entry_pow_integral {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {i k : Fin N} (hki : k ≠ i) (n : ℕ) :
    ∫ w, (skScaledMatrix (fun _ ↦ t) w i k) ^ (2 * n) ∂skStdMeasure N =
      (t / N) ^ n * (Nat.doubleFactorial (2 * n - 1) : ℝ) := by
  simp_rw [skScaledMatrix_entry_pow_eq ht hki n, integral_const_mul,
    integral_eval_pow_two_mul_skStdMeasure (skBondOfNe hki) n]

private lemma skBondUpdate_mul_skScaledMatrix_eq {N : ℕ} (s w : SKBond N → ℝ)
    {i k : Fin N} (hki : k ≠ i) {r : ℝ} (hr : 0 ≤ r) :
    skBondUpdate (skScaledMatrix s w) i k (r * skScaledMatrix s w i k) =
      skScaledMatrix (Function.update s (skBondOfNe hki) (r ^ 2 * s (skBondOfNe hki))) w := by
  let e : SKBond N := skBondOfNe hki
  have hfun : (fun e' : SKBond N ↦
      √(Function.update s e (r ^ 2 * s e) e' / N) * w e') =
      Function.update (fun e' : SKBond N ↦ √(s e' / N) * w e') e (r * (√(s e / N) * w e)) := by
    ext e'; by_cases he : e' = e
    · subst he; simp only [Function.update_self, mul_div_assoc, Real.sqrt_mul (sq_nonneg r),
        Real.sqrt_sq hr, mul_assoc]
    · simp [Function.update_of_ne he]
  simp only [skScaledMatrix_def, hfun, skSymMatrix_update, skBondUpdate_skBondOfNe,
    skSymMatrix_skBondOfNe _ hki, e]

/-- Zeroing bond `(i, k)` of `skScaledMatrix s w` makes it independent of coordinate
`skBondOfNe hki` of `w`. -/
lemma skBondUpdate_zero_indep {N : ℕ} (s : SKBond N → ℝ) {i k : Fin N} (hki : k ≠ i)
    (w : SKBond N → ℝ) (y : ℝ) :
    skBondUpdate (skScaledMatrix s (Function.update w (skBondOfNe hki) y)) i k 0 =
      skBondUpdate (skScaledMatrix s w) i k 0 := by
  rw [skBondUpdate_zero_skScaledMatrix_eq s (Function.update w (skBondOfNe hki) y) hki,
    skBondUpdate_zero_skScaledMatrix_eq s w hki]
  change skSymMatrix (fun e' ↦ √(Function.update s (skBondOfNe hki) 0 e' / N) *
      Function.update w (skBondOfNe hki) y e') =
    skSymMatrix (fun e' ↦ √(Function.update s (skBondOfNe hki) 0 e' / N) * w e')
  congr 1; funext e'; by_cases he : e' = skBondOfNe hki <;> simp [he]

/-- Updates on distinct bonds `(i, k)` and `(i, l)` (`k ≠ l`, `l ≠ i`) commute. -/
lemma skBondUpdate_zero_comm {N : ℕ} (g : Fin N → Fin N → ℝ)
    {i k l : Fin N} (hkl : k ≠ l) (hli : l ≠ i) (y z : ℝ) :
    skBondUpdate (skBondUpdate g i k y) i l z = skBondUpdate (skBondUpdate g i l z) i k y := by
  ext a b; simp only [skBondUpdate_def]
  by_cases h1 : (a = i ∧ b = k) ∨ (a = k ∧ b = i) <;>
    by_cases h2 : (a = i ∧ b = l) ∨ (a = l ∧ b = i)
  · exfalso; rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
      rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩ <;> simp_all
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma skBondUpdate_eq_zero_add_smul {N : ℕ} (g : Fin N → Fin N → ℝ)
    (i k : Fin N) (y : ℝ) :
    skBondUpdate g i k y = skBondUpdate g i k 0 +
      y • (fun a b : Fin N ↦ if (a = i ∧ b = k) ∨ (a = k ∧ b = i) then (1 : ℝ) else 0) := by
  ext a b; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, skBondUpdate_def]
  split_ifs <;> ring

private lemma skBondUpdate_mul_continuous {N : ℕ} (s : SKBond N → ℝ) (i k : Fin N) :
    Continuous (fun p : (SKBond N → ℝ) × ℝ ↦
      skBondUpdate (skScaledMatrix s p.1) i k (p.2 * skScaledMatrix s p.1 i k)) :=
  continuous_pi fun a ↦ continuous_pi fun b ↦ by
    simp only [skBondUpdate_def]; split_ifs
    · exact continuous_snd.mul (((continuous_apply k).comp
        ((continuous_apply i).comp (continuous_skScaledMatrix s))).comp continuous_fst)
    · exact ((continuous_apply b).comp
        ((continuous_apply a).comp (continuous_skScaledMatrix s))).comp continuous_fst

end PairBondDerivativeAndCalculus

section DiagonalAndIntegralRemainderTerms

/-- Diagonal $k = j$ summand $L^2$ bound (`O(N⁻²)`) for the two-point TAP remainder sum. -/
lemma term_diag_j_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
      ∫ w, (skScaledMatrix (fun _ ↦ t) w i j *
        (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j j -
          skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ j j -
          skScaledMatrix (fun _ ↦ t) w i j *
            ((1 - skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j ^ 2) *
                skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j -
              2 * skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i *
                skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j *
                skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j j))) ^ 2
        ∂skStdMeasure N ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨C_mag, _, hMag⟩ := skMag_sub_removed_sq_integral_le ht0 ht1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨8 * Real.log 2 * C_mag + 384 * (Real.log 2) ^ 2, by positivity,
    fun N h τ i j hij ↦ ?_⟩
  let s : SKBond N → ℝ := fun _ ↦ t; let g (w : SKBond N → ℝ) := skScaledMatrix s w
  let g₀ (w : SKBond N → ℝ) := skBondUpdate (g w) i j 0; let e : SKBond N := skBondOfNe hij.symm
  let D₀ (w : SKBond N → ℝ) : ℝ := (skMag (g₀ w) h ∅ ∅ τ j - skMag (g₀ w) h ∅ {i} τ j) ^ 2
  have hLHS_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    (((polyDerivBounded_entry i j).mul
      (((pdb2 h ∅ ∅ τ j j).sub (pdb2 h ∅ {i} τ j j)).sub
        ((polyDerivBounded_entry i j).mul
          ((((polyDerivBounded_const 1).sub ((pdbM h ∅ ∅ τ j).sq)).mul (pdb2 h ∅ ∅ τ i j)).sub
            ((((pdbM h ∅ ∅ τ i).smul 2).mul (pdbM h ∅ ∅ τ j)).mul (pdb2 h ∅ ∅ τ j j)))))).sq)
  have hD0_cont : Continuous D₀ := Continuous.pow
    ((((pdbM h ∅ ∅ τ j).sub (pdbM h ∅ {i} τ j)).comp_clm
      (skBondUpdateZeroCLM i j)).1.continuous.comp (continuous_skScaledMatrix s)) 2
  have hD0_e_int := integrable_eval_pow_mul_of_bounded e 1 hD0_cont (M := 4) fun w ↦ by
    have hm1 := abs_le.mp (abs_skMag_le_one (g₀ w) h ∅ ∅ τ j)
    have hm2 := abs_le.mp (abs_skMag_le_one (g₀ w) h ∅ {i} τ j)
    rw [abs_of_nonneg (sq_nonneg _)]; dsimp [D₀]; nlinarith
  have hg4_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    ((polyDerivBounded_entry i j).pow 4)
  have h1_int : Integrable (fun w ↦ 8 * (g w i j) ^ 2 * D₀ w) (skStdMeasure N) :=
    (hD0_e_int.const_mul (8 * (t / N))).congr (ae_of_all _ fun w ↦ by
      dsimp [g, s]; rw [skScaledMatrix_entry_pow_eq ht0 hij.symm 1 w, pow_one]; ring)
  have hpt (w : SKBond N → ℝ) :
      (g w i j * (skTwoPt (g w) h ∅ ∅ τ j j - skTwoPt (g w) h ∅ {i} τ j j -
        g w i j * ((1 - skMag (g w) h ∅ ∅ τ j ^ 2) * skTwoPt (g w) h ∅ ∅ τ i j -
          2 * skMag (g w) h ∅ ∅ τ i * skMag (g w) h ∅ ∅ τ j *
            skTwoPt (g w) h ∅ ∅ τ j j))) ^ 2 ≤
        8 * (g w i j) ^ 2 * D₀ w + 128 * (g w i j) ^ 4 := by
    have hm_diff : |skMag (g w) h ∅ ∅ τ j - skMag (g₀ w) h ∅ ∅ τ j| ≤ 2 * |g w i j| := by
      let φ : ℝ → ℝ := fun y' ↦ skMag (skBondUpdate (g w) i j y') h ∅ ∅ τ j
      have hcd : ContDiff ℝ 1 φ := (contDiff_skMag h ∅ ∅ τ j).comp (contDiff_skBondUpdate _ i j)
      simpa only [φ, g, skBondUpdate_apply_self (skScaledMatrix_symm s w) i j] using
        abs_sub_le_mul_of_hasDerivAt (fun z ↦ (hcd.differentiable one_ne_zero z).hasDerivAt)
          (hcd.deriv' (n := 0)).continuous
          (fun z ↦ abs_deriv_skMag_bondUpdate_le (g w) h ∅ ∅ i j τ j z) (g w i j)
    have hm_rem : skMag (g w) h ∅ {i} τ j = skMag (g₀ w) h ∅ {i} τ j := by
      have h0 := skMag_bondUpdate_of_mem_right (g w) h hij
        (Or.inl (mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩)) τ j (g w i j)
      rwa [skBondUpdate_apply_self (skScaledMatrix_symm s w) i j] at h0
    have htri : |skMag (g w) h ∅ {i} τ j - skMag (g w) h ∅ ∅ τ j| ≤
        |skMag (g₀ w) h ∅ ∅ τ j - skMag (g₀ w) h ∅ {i} τ j| + 2 * |g w i j| := by
      rw [hm_rem, abs_sub_comm (skMag (g₀ w) h ∅ {i} τ j) (skMag (g w) h ∅ ∅ τ j)]
      linarith [abs_sub_le (skMag (g w) h ∅ ∅ τ j) (skMag (g₀ w) h ∅ ∅ τ j)
        (skMag (g₀ w) h ∅ {i} τ j)]
    have hsum_bd : |skMag (g w) h ∅ {i} τ j + skMag (g w) h ∅ ∅ τ j| ≤ 2 := by
      have b1 := abs_le.mp (abs_skMag_le_one (g w) h ∅ {i} τ j)
      have b2 := abs_le.mp (abs_skMag_le_one (g w) h ∅ ∅ τ j)
      rw [abs_le]; constructor <;> linarith
    have hpart2 : |(1 - skMag (g w) h ∅ ∅ τ j ^ 2) * skTwoPt (g w) h ∅ ∅ τ i j -
        2 * skMag (g w) h ∅ ∅ τ i * skMag (g w) h ∅ ∅ τ j * skTwoPt (g w) h ∅ ∅ τ j j| ≤ 4 := by
      have hmj := abs_le.mp (abs_skMag_le_one (g w) h ∅ ∅ τ j)
      have h1mj : |1 - skMag (g w) h ∅ ∅ τ j ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (skMag (g w) h ∅ ∅ τ j)]
      have hb1 : |(1 - skMag (g w) h ∅ ∅ τ j ^ 2) * skTwoPt (g w) h ∅ ∅ τ i j| ≤ 2 := by
        rw [abs_mul]
        exact (mul_le_mul h1mj (abs_skTwoPt_le (g w) h ∅ ∅ τ i j)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
      have hb2 : |2 * skMag (g w) h ∅ ∅ τ i * skMag (g w) h ∅ ∅ τ j *
          skTwoPt (g w) h ∅ ∅ τ j j| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
        have hmi1 := abs_skMag_le_one (g w) h ∅ ∅ τ i
        have hmj1 := abs_skMag_le_one (g w) h ∅ ∅ τ j
        have hmjj1 := abs_skTwoPt_self_le_one (g w) h ∅ ∅ τ j
        have hp1 : 2 * |skMag (g w) h ∅ ∅ τ i| * |skMag (g w) h ∅ ∅ τ j| ≤ 2 :=
          (mul_le_mul (by linarith) hmj1 (abs_nonneg _) zero_le_two).trans_eq (mul_one 2)
        exact (mul_le_mul hp1 hmjj1 (abs_nonneg _) zero_le_two).trans_eq (mul_one 2)
      linarith [abs_sub ((1 - skMag (g w) h ∅ ∅ τ j ^ 2) * skTwoPt (g w) h ∅ ∅ τ i j)
        (2 * skMag (g w) h ∅ ∅ τ i * skMag (g w) h ∅ ∅ τ j * skTwoPt (g w) h ∅ ∅ τ j j)]
    have hp1 : |skTwoPt (g w) h ∅ ∅ τ j j - skTwoPt (g w) h ∅ {i} τ j j| ≤
        2 * |skMag (g₀ w) h ∅ ∅ τ j - skMag (g₀ w) h ∅ {i} τ j| + 4 * |g w i j| := by
      rw [show skTwoPt (g w) h ∅ ∅ τ j j - skTwoPt (g w) h ∅ {i} τ j j =
        (skMag (g w) h ∅ {i} τ j - skMag (g w) h ∅ ∅ τ j) *
          (skMag (g w) h ∅ {i} τ j + skMag (g w) h ∅ ∅ τ j) by
          rw [skTwoPt_self, skTwoPt_self]; ring,
        abs_mul]
      exact (mul_le_mul htri hsum_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    let B := skTwoPt (g w) h ∅ ∅ τ j j - skTwoPt (g w) h ∅ {i} τ j j -
      g w i j * ((1 - skMag (g w) h ∅ ∅ τ j ^ 2) * skTwoPt (g w) h ∅ ∅ τ i j -
        2 * skMag (g w) h ∅ ∅ τ i * skMag (g w) h ∅ ∅ τ j * skTwoPt (g w) h ∅ ∅ τ j j)
    have hZ : |B| ≤ 2 * |skMag (g₀ w) h ∅ ∅ τ j - skMag (g₀ w) h ∅ {i} τ j| + 8 * |g w i j| := by
      have h2 := mul_le_mul_of_nonneg_left hpart2 (abs_nonneg (g w i j)); rw [← abs_mul] at h2
      dsimp only [B]
      linarith [abs_sub (skTwoPt (g w) h ∅ ∅ τ j j - skTwoPt (g w) h ∅ {i} τ j j)
        (g w i j * ((1 - skMag (g w) h ∅ ∅ τ j ^ 2) * skTwoPt (g w) h ∅ ∅ τ i j -
          2 * skMag (g w) h ∅ ∅ τ i * skMag (g w) h ∅ ∅ τ j * skTwoPt (g w) h ∅ ∅ τ j j))]
    let A := |skMag (g₀ w) h ∅ ∅ τ j - skMag (g₀ w) h ∅ {i} τ j|
    have hZ2 : B ^ 2 ≤ 8 * A ^ 2 + 128 * (g w i j) ^ 2 := by
      rw [← sq_abs B]
      have hp := pow_le_pow_left₀ (abs_nonneg B) hZ 2
      have hsq : (2 * A + 8 * |g w i j|) ^ 2 ≤ 8 * A ^ 2 + 128 * (g w i j) ^ 2 := by
        rw [← sq_abs (g w i j)]; nlinarith [sq_nonneg (2 * A - 8 * |g w i j|)]
      exact hp.trans hsq
    change (g w i j * B) ^ 2 ≤ _
    rw [mul_pow]
    calc (g w i j) ^ 2 * B ^ 2 ≤ (g w i j) ^ 2 * (8 * A ^ 2 + 128 * (g w i j) ^ 2) :=
          mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
      _ = 8 * (g w i j) ^ 2 * D₀ w + 128 * (g w i j) ^ 4 := by dsimp [D₀, A]; rw [sq_abs]; ring
  have him := integral_mono hLHS_int (h1_int.fun_add (hg4_int.const_mul 128)) hpt
  rw [integral_add h1_int (hg4_int.const_mul 128), integral_const_mul] at him
  have hterm1 : ∫ w, 8 * (g w i j) ^ 2 * D₀ w ∂skStdMeasure N ≤
      8 * Real.log 2 * C_mag / (N : ℝ) ^ 2 := by
    rw [show (fun w ↦ 8 * (g w i j) ^ 2 * D₀ w) =
      fun w ↦ (8 * (t / N)) * ((w e) ^ (2 * 1) * D₀ w) from funext fun w ↦ by
        dsimp [g, s]; rw [skScaledMatrix_entry_pow_eq ht0 hij.symm 1 w, pow_one]; ring,
      integral_const_mul, integral_eval_pow_mul_of_indep e 1 (fun w y ↦ by
        dsimp [D₀, g₀, g]; rw [skBondUpdate_zero_indep s hij.symm w y]) hD0_e_int]
    have hdf : (Nat.doubleFactorial (2 * 1 - 1) : ℝ) = 1 := by norm_num [Nat.doubleFactorial]
    rw [hdf, one_mul]
    simp_rw [show ∀ w, D₀ w = (skMag (skScaledMatrix (Function.update s e 0) w) h ∅ ∅ τ j -
      skMag (skScaledMatrix (Function.update s e 0) w) h ∅ {i} τ j) ^ 2 from fun w ↦ by
      dsimp [D₀, g₀, g]; rw [skBondUpdate_zero_skScaledMatrix_eq s w hij.symm]]
    have hmb := hMag N h (update_const_mem_Icc ht0 e le_rfl ht0)
      ∅ (notMem_empty i) hij.symm (notMem_empty j) τ
    simp only [insert_empty_eq] at hmb
    calc 8 * (t / N) * ∫ w, (skMag (skScaledMatrix (Function.update s e 0) w) h ∅ ∅ τ j -
          skMag (skScaledMatrix (Function.update s e 0) w) h ∅ {i} τ j) ^ 2 ∂skStdMeasure N
        ≤ 8 * (Real.log 2 / N) * (C_mag / (N : ℝ)) :=
          mul_le_mul (by gcongr) hmb (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = 8 * Real.log 2 * C_mag / (N : ℝ) ^ 2 := by ring
  have hterm2 : ∫ w, (skScaledMatrix s w i j) ^ 4 ∂skStdMeasure N ≤
      3 * (Real.log 2) ^ 2 / (N : ℝ) ^ 2 := by
    have h4 := skScaledMatrix_entry_pow_integral ht0 hij.symm 2
    have hdf : (Nat.doubleFactorial (2 * 2 - 1) : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    rw [show (2 * 2 : ℕ) = 4 by rfl, hdf] at h4; dsimp only [s]; rw [h4]
    have ht2 : t ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ ht0 ht1.le 2
    calc (t / N) ^ 2 * 3 = 3 * t ^ 2 / (N : ℝ) ^ 2 := by ring
      _ ≤ 3 * (Real.log 2) ^ 2 / (N : ℝ) ^ 2 := by gcongr
  refine him.trans ?_
  calc ∫ a, 8 * (g a i j) ^ 2 * D₀ a ∂skStdMeasure N +
        128 * ∫ a, (skScaledMatrix s a i j) ^ 4 ∂skStdMeasure N
      ≤ 8 * Real.log 2 * C_mag / (N : ℝ) ^ 2 +
          128 * (3 * (Real.log 2) ^ 2 / (N : ℝ) ^ 2) :=
        add_le_add hterm1 (mul_le_mul_of_nonneg_left hterm2 (by norm_num))
    _ = (8 * Real.log 2 * C_mag + 384 * (Real.log 2) ^ 2) / (N : ℝ) ^ 2 := by ring

private lemma fubini_cs_remainder_sq_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2)
    {i j : Fin N} (hij : i ≠ j) {M C_d : ℝ} (hM : 0 ≤ M) (hCd : 0 < C_d)
    {c : ℝ → ℝ} (hc : Continuous c) (hcbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |c s| ≤ 1)
    {K : Fin N → (SKBond N → ℝ) → ℝ → ℝ}
    (hK_cont : ∀ k ∈ (Finset.univ.erase i).erase j,
      Continuous (fun p : (SKBond N → ℝ) × ℝ ↦ K k p.1 p.2))
    (hK_bd : ∀ k ∈ (Finset.univ.erase i).erase j, ∀ w s, |K k w s| ≤ M)
    (hK_pow4 : ∀ k ∈ (Finset.univ.erase i).erase j, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ w, (K k w s) ^ 4 ∂skStdMeasure N ≤ C_d / (N : ℝ)) :
    let off := (Finset.univ.erase i).erase j
    let g := fun w ↦ skScaledMatrix (fun _ ↦ t) w
    Integrable (fun w ↦ (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, c s * K k w s) ^ 2)
      (skStdMeasure N) ∧
    ∫ w, (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, c s * K k w s) ^ 2 ∂skStdMeasure N ≤
      √(10395 * (Real.log 2) ^ 6 * C_d) / (N : ℝ) ^ (3 / 2 : ℝ) := by
  intro off g
  have hNpos : (0 : ℝ) < N := nat_pos_of_ne_tb hij
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_g : ℝ := 10395 * (Real.log 2) ^ 6
  have hg_c (k : Fin N) : Continuous (fun w ↦ g w i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp (continuous_skScaledMatrix (fun _ ↦ t)))
  have hK_w (k : Fin N) (hk : k ∈ off) (s : ℝ) : Continuous (fun w ↦ K k w s) :=
    (hK_cont k hk).comp (continuous_id.prodMk continuous_const)
  have hK_s (k : Fin N) (hk : k ∈ off) (w : SKBond N → ℝ) : Continuous (fun s ↦ K k w s) :=
    (hK_cont k hk).comp (continuous_const.prodMk continuous_id)
  have hI_cont (k : Fin N) (hk : k ∈ off) :
      Continuous (fun w ↦ ∫ s in (0 : ℝ)..1, c s * K k w s) :=
    continuous_intervalIntegral_of_bounded
      ((hc.comp continuous_snd).mul (hK_cont k hk)) fun w s hs ↦ by
        rw [abs_mul]; exact (mul_le_mul (hcbd s ⟨hs.1.le, hs.2⟩) (hK_bd k hk w s)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hJ_cont (k : Fin N) (hk : k ∈ off) :
      Continuous (fun w ↦ ∫ s in (0 : ℝ)..1, (K k w s) ^ 2) :=
    continuous_intervalIntegral_of_bounded (Continuous.pow (hK_cont k hk) 2) fun w s _ ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK_bd k hk w s) 2
  have hI_bd (k : Fin N) (hk : k ∈ off) (w : SKBond N → ℝ) :
      |∫ s in (0 : ℝ)..1, c s * K k w s| ≤ M :=
    abs_intervalIntegral_le_of_bounded (hc.mul (hK_s k hk w)) fun s hs ↦ by
      change |c s * K k w s| ≤ M
      rw [abs_mul]; exact (mul_le_mul (hcbd s hs) (hK_bd k hk w s)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hJ_bd (k : Fin N) (hk : k ∈ off) (w : SKBond N → ℝ) :
      |∫ s in (0 : ℝ)..1, (K k w s) ^ 2| ≤ M ^ 2 :=
    abs_intervalIntegral_le_of_bounded (Continuous.pow (hK_s k hk w) 2) fun s _ ↦ by
      change |(K k w s) ^ 2| ≤ M ^ 2
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK_bd k hk w s) 2
  have hg_bd (w : SKBond N → ℝ) (k : Fin N) : |g w i k| ≤ √t * (1 + ‖w‖) :=
    ((norm_le_pi_norm (g w i) k).trans (norm_le_pi_norm (g w) i)).trans
      ((norm_skScaledMatrix_le ht0 (fun _ ↦ ht0) (fun _ ↦ le_rfl) w).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg t)))
  have hLHS_int : Integrable (fun w ↦
      (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, c s * K k w s) ^ 2) (skStdMeasure N) := by
    have hcont : Continuous (fun w ↦
        (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, c s * K k w s) ^ 2) :=
      Continuous.pow (continuous_finsetSum off fun k hk ↦
        (Continuous.pow (hg_c k) 3).mul (hI_cont k hk)) 2
    refine integrable_of_abs_le_const_add_norm_pow hcont.measurable.aestronglyMeasurable
      (((N : ℝ) * (√t) ^ 3 * M) ^ 2) 6 fun w ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hsum : |∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, c s * K k w s| ≤
        (N : ℝ) * (√t) ^ 3 * M * (1 + ‖w‖) ^ 3 :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((finset_sum_le_nat_mul off
        (B := (√t) ^ 3 * M * (1 + ‖w‖) ^ 3) (by positivity) fun k hk ↦ by
          rw [abs_mul, abs_pow]
          exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hg_bd w k) 3) (hI_bd k hk w)
            (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_pow]; ring)).trans_eq (by ring))
    exact (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans_eq (by rw [mul_pow, ← pow_mul])
  refine ⟨hLHS_int, ?_⟩
  let J : Fin N → (SKBond N → ℝ) → ℝ :=
    fun k w ↦ (g w i k) ^ 6 * ∫ s in (0 : ℝ)..1, (K k w s) ^ 2
  have hg6_int (k : Fin N) := integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
    ((polyDerivBounded_entry i k).pow 6)
  have hJ_int (k : Fin N) (hk : k ∈ off) : Integrable (J k) (skStdMeasure N) :=
    ((hg6_int k).const_mul (M ^ 2)).mono'
      ((Continuous.pow (hg_c k) 6).mul (hJ_cont k hk)).measurable.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact (mul_le_mul_of_nonneg_left (hJ_bd k hk w) (by positivity)).trans_eq
          (by rw [← abs_pow, abs_of_nonneg (by positivity)]; ring))
  have him := integral_mono hLHS_int ((integrable_finsetSum off hJ_int).const_mul (N : ℝ))
    fun w ↦ by
    have hcs := sq_sum_le_card_mul_sum_sq (s := off)
      (f := fun k ↦ (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, c s * K k w s)
    have hterm (k : Fin N) (hk : k ∈ off) :
        ((g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, c s * K k w s) ^ 2 ≤ J k w := by
      rw [mul_pow, show ((g w i k) ^ 3) ^ 2 = (g w i k) ^ 6 by ring]
      exact mul_le_mul_of_nonneg_left
        (sq_intervalIntegral_le_integral_sq hc (hK_s k hk w) hcbd) (by positivity)
    have hcard : (off.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ off).trans_eq (Fintype.card_fin N)
    exact hcs.trans ((Finset.sum_le_sum hterm |> mul_le_mul_of_nonneg_left <|
      Nat.cast_nonneg _).trans (mul_le_mul_of_nonneg_right hcard
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _))))
  rw [integral_const_mul, integral_finsetSum off hJ_int] at him
  have hterm_J (k : Fin N) (hk : k ∈ off) :
      ∫ w, J k w ∂skStdMeasure N ≤ √(C_g * C_d) / (N : ℝ) ^ (7 / 2 : ℝ) := by
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp_rw [show ∀ w, J k w = ∫ s in (0 : ℝ)..1, (g w i k) ^ 6 * (K k w s) ^ 2 from fun w ↦ by
      dsimp [J]; rw [intervalIntegral.integral_const_mul]]
    have h_prod_int : Integrable
        (Function.uncurry fun (s : ℝ) (w : SKBond N → ℝ) ↦ (g w i k) ^ 6 * (K k w s) ^ 2)
        ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod (skStdMeasure N)) := by
      rw [Set.uIoc_of_le zero_le_one]
      have hpc : Continuous
          (Function.uncurry fun (s : ℝ) (w : SKBond N → ℝ) ↦ (g w i k) ^ 6 * (K k w s) ^ 2) :=
        (((hg_c k).comp continuous_snd).pow 6).mul
          (((hK_cont k hk).comp (continuous_snd.prodMk continuous_fst)).pow 2)
      exact ((integrable_const (M ^ 2)).mul_prod (hg6_int k)).mono'
        hpc.measurable.aestronglyMeasurable (ae_of_all _ fun p ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (sq_nonneg _), ← sq_abs (K k p.2 p.1)]
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
            (hK_bd k hk p.2 p.1) 2) (by positivity)).trans_eq (mul_comm _ _))
    rw [← intervalIntegral_integral_swap h_prod_int]
    have hs_bd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
        ∫ w, (g w i k) ^ 6 * (K k w s) ^ 2 ∂skStdMeasure N ≤
          √((C_g / (N : ℝ) ^ 6) * (C_d / (N : ℝ))) := by
      have hf2_bd : ∫ w, ((g w i k) ^ 6) ^ 2 ∂skStdMeasure N ≤ C_g / (N : ℝ) ^ 6 := by
        rw [show (fun w ↦ ((g w i k) ^ 6) ^ 2) = fun w ↦ (g w i k) ^ (2 * 6) from
          funext fun w ↦ by ring]
        dsimp [g]; rw [skScaledMatrix_entry_pow_integral ht0 hki 6]
        have hdf : (Nat.doubleFactorial (2 * 6 - 1) : ℝ) = 10395 := by
          norm_num [Nat.doubleFactorial]
        have ht6 : t ^ 6 ≤ (Real.log 2) ^ 6 := pow_le_pow_left₀ ht0 ht1.le 6
        rw [hdf]; calc (t / N) ^ 6 * 10395 = 10395 * t ^ 6 / (N : ℝ) ^ 6 := by ring
          _ ≤ 10395 * (Real.log 2) ^ 6 / (N : ℝ) ^ 6 := by gcongr
      have hg2_bd : ∫ w, ((K k w s) ^ 2) ^ 2 ∂skStdMeasure N ≤ C_d / (N : ℝ) := by
        simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
          hK_pow4 k hk s hs
      have hf2_int : Integrable (fun w ↦ ((g w i k) ^ 6) ^ 2) (skStdMeasure N) := by
        simpa only [show ∀ x : ℝ, (x ^ 6) ^ 2 = x ^ 12 from fun x ↦ by ring] using
          integrable_comp_skScaledMatrix_of_polyDerivBounded (fun _ ↦ t)
            ((polyDerivBounded_entry i k).pow 12)
      have hg2_int : Integrable (fun w ↦ ((K k w s) ^ 2) ^ 2) (skStdMeasure N) :=
        integrable_of_cont_bounded_tb (((hK_w k hk s).pow 2).pow 2) (M := M ^ 4) fun w ↦ by
          rw [show ((K k w s) ^ 2) ^ 2 = (K k w s) ^ 4 by ring, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK_bd k hk w s) 4
      have hfg_int : Integrable (fun w ↦ (g w i k) ^ 6 * (K k w s) ^ 2) (skStdMeasure N) :=
        ((hg6_int k).const_mul (M ^ 2)).mono'
          (((hg_c k).pow 6).mul ((hK_w k hk s).pow 2)).measurable.aestronglyMeasurable
          (ae_of_all _ fun w ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
              abs_of_nonneg (sq_nonneg _), ← sq_abs (K k w s)]
            exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
              (hK_bd k hk w s) 2) (by positivity)).trans_eq (mul_comm _ _))
      exact integral_mul_le_sqrt_of_sq_le hf2_int hg2_int hfg_int
        (A := C_g / (N : ℝ) ^ 6) (B := C_d / (N : ℝ)) (by dsimp [C_g]; positivity) (by positivity)
        hf2_bd hg2_bd
    have him_s := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_iff.mpr h_prod_int.integral_prod_left)
      (intervalIntegrable_const (μ := volume)) hs_bd
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at him_s
    have hsqrt_eq : √((C_g / (N : ℝ) ^ 6) * (C_d / (N : ℝ))) =
        √(C_g * C_d) / (N : ℝ) ^ (7 / 2 : ℝ) := by
      have hden : ((N : ℝ) ^ 6 * (N : ℝ)) = ((N : ℝ) ^ (7 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_two ((N : ℝ) ^ (7 / 2 : ℝ)), ← Real.rpow_mul hNpos.le]; norm_num; ring
      rw [div_mul_div_comm, hden, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    exact him_s.trans_eq hsqrt_eq
  have hNexp : (N : ℝ) ^ (7 / 2 : ℝ) = (N : ℝ) ^ 2 * (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_two (N : ℝ), ← Real.rpow_add hNpos]; congr 1; norm_num
  calc ∫ w, (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, c s * K k w s) ^ 2 ∂skStdMeasure N
      ≤ (N : ℝ) * ((N : ℝ) * (√(C_g * C_d) / (N : ℝ) ^ (7 / 2 : ℝ))) :=
        him.trans (mul_le_mul_of_nonneg_left
          (finset_sum_le_nat_mul off (by positivity) hterm_J) hNpos.le)
    _ = √(C_g * C_d) / (N : ℝ) ^ (3 / 2 : ℝ) := by rw [hNexp]; field_simp [hNpos.ne']

private noncomputable def skMagBondDeriv {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k a : Fin N) (g : Fin N → Fin N → ℝ) : ℝ :=
  skMag g h ∅ ∅ τ i * skTwoPt g h ∅ ∅ τ k a +
    skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ i a +
    skThreePt g h ∅ ∅ τ i k a

/-- Closed-form right-hand side of $\partial_{ik} m_{kj}$ for unconditioned Gibbs expectations:
$(1 - m_k^2) m_{ij} - 2 m_i m_k m_{kj} - m_{ik} m_{jk} - m_k m_{ijk}$. -/
noncomputable def skTwoPtBondDeriv {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k j : Fin N) (g : Fin N → Fin N → ℝ) : ℝ :=
  (1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j -
    2 * skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j -
    skTwoPt g h ∅ ∅ τ i k * skTwoPt g h ∅ ∅ τ j k -
    skMag g h ∅ ∅ τ k * skThreePt g h ∅ ∅ τ i j k

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skTwoPtBondDeriv`. -/
theorem skTwoPtBondDeriv_def {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k j : Fin N) (g : Fin N → Fin N → ℝ) :
    skTwoPtBondDeriv h τ i k j g =
      (1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j -
        2 * skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j -
        skTwoPt g h ∅ ∅ τ i k * skTwoPt g h ∅ ∅ τ j k -
        skMag g h ∅ ∅ τ k * skThreePt g h ∅ ∅ τ i j k := by
  unfold skTwoPtBondDeriv; rfl

/-- Single-bond derivative along `(i, k)` of the leading linear TAP coefficient
$(1 - m_k^2) m_{ij} - 2 m_i m_k m_{kj}$. -/
noncomputable def skTapCoeffDeriv {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k j : Fin N) (g : Fin N → Fin N → ℝ) : ℝ :=
  (-2 * skMag g h ∅ ∅ τ k * skMagBondDeriv h τ i k k g) * skTwoPt g h ∅ ∅ τ i j +
    (1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPtBondDeriv h τ k i j g -
    2 * (skMagBondDeriv h τ i k i g * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j +
      skMag g h ∅ ∅ τ i * skMagBondDeriv h τ i k k g * skTwoPt g h ∅ ∅ τ k j +
      skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPtBondDeriv h τ i k j g)

/-- `skTapCoeffDeriv` is $C^2$ with polynomial-growth derivatives on coupling matrices. -/
lemma polyDerivBounded_skTapCoeffDeriv {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k j : Fin N) : PolyDerivBounded (skTapCoeffDeriv h τ i k j) := by
  have hm (a : Fin N) : PolyDerivBounded (skMagBondDeriv h τ i k a) :=
    (((pdbM h ∅ ∅ τ i).mul (pdb2 h ∅ ∅ τ k a)).add
      ((pdbM h ∅ ∅ τ k).mul (pdb2 h ∅ ∅ τ i a))).add (pdb3 h ∅ ∅ τ i k a)
  have ht (a b : Fin N) : PolyDerivBounded (skTwoPtBondDeriv h τ a b j) :=
    ((((polyDerivBounded_const 1).sub ((pdbM h ∅ ∅ τ b).sq)).mul (pdb2 h ∅ ∅ τ a j)).sub
      ((((pdbM h ∅ ∅ τ a).smul 2).mul (pdbM h ∅ ∅ τ b)).mul (pdb2 h ∅ ∅ τ b j))).sub
      ((pdb2 h ∅ ∅ τ a b).mul (pdb2 h ∅ ∅ τ j b)) |>.sub
      ((pdbM h ∅ ∅ τ b).mul (pdb3 h ∅ ∅ τ a j b))
  have hp1 : PolyDerivBounded (fun g ↦
      (-2 * skMag g h ∅ ∅ τ k * skMagBondDeriv h τ i k k g) * skTwoPt g h ∅ ∅ τ i j +
        (1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPtBondDeriv h τ k i j g) :=
    ((((pdbM h ∅ ∅ τ k).smul (-2)).mul (hm k)).mul (pdb2 h ∅ ∅ τ i j)).add
      (((polyDerivBounded_const 1).sub ((pdbM h ∅ ∅ τ k).sq)).mul (ht k i))
  have hp2 : PolyDerivBounded (fun g ↦
      2 * (skMagBondDeriv h τ i k i g * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j +
        skMag g h ∅ ∅ τ i * skMagBondDeriv h τ i k k g * skTwoPt g h ∅ ∅ τ k j +
        skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPtBondDeriv h τ i k j g)) :=
    ((((hm i).mul (pdbM h ∅ ∅ τ k)).mul (pdb2 h ∅ ∅ τ k j)).add
      (((pdbM h ∅ ∅ τ i).mul (hm k)).mul (pdb2 h ∅ ∅ τ k j)) |>.add
      (((pdbM h ∅ ∅ τ i).mul (pdbM h ∅ ∅ τ k)).mul (ht i k))).smul 2
  exact hp1.sub hp2

/-- Single-bond derivative identity for $(1 - m_k^2) m_{ij} - 2 m_i m_k m_{kj}$ along bond
`(i, k)` (`i ≠ k`). -/
lemma hasDerivAt_tapCoeff_bondUpdate {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i k : Fin N} (hik : i ≠ k)
    (τ : Fin N → Bool) (j : Fin N) (y : ℝ) :
    HasDerivAt (fun y' ↦
        (1 - skMag (skBondUpdate g i k y') h ∅ ∅ τ k ^ 2) *
          skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ i j -
        2 * skMag (skBondUpdate g i k y') h ∅ ∅ τ i *
          skMag (skBondUpdate g i k y') h ∅ ∅ τ k *
          skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ k j)
      (skTapCoeffDeriv h τ i k j (skBondUpdate g i k y)) y := by
  have hswap : ∀ y', skBondUpdate g i k y' = skBondUpdate g k i y' := fun y' ↦ by
    ext a b; simp only [skBondUpdate_def]; split_ifs <;> tauto
  have hdi := hasDerivAt_skMag_bondUpdate (A := ∅) (B := ∅) g h hik (by simp) (by simp) τ i y
  have hdk := hasDerivAt_skMag_bondUpdate (A := ∅) (B := ∅) g h hik (by simp) (by simp) τ k y
  have hdkj := hasDerivAt_skTwoPt_bondUpdate_pair hsym h hik τ j y
  have hdij : HasDerivAt (fun y' ↦ skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ i j)
      (skTwoPtBondDeriv h τ k i j (skBondUpdate g i k y)) y := by
    have h0 := hasDerivAt_skTwoPt_bondUpdate_pair hsym h hik.symm τ j y
    simp_rw [← hswap] at h0; exact h0
  refine ((((hdk.pow 2).const_sub 1).mul hdij).sub
    (((hdi.const_mul 2).mul hdk).mul hdkj)).congr_deriv ?_
  dsimp [skTapCoeffDeriv, skMagBondDeriv, skTwoPtBondDeriv]
  rw [skTwoPt_self, skTwoPt_self, skTwoPt_symm (skBondUpdate g i k y) h ∅ ∅ τ k i]; ring

private lemma abs_skTwoPtBondDeriv_le {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k j : Fin N) (g : Fin N → Fin N → ℝ) :
    |skTwoPtBondDeriv h τ i k j g| ≤
      |skTwoPt g h ∅ ∅ τ i j| + 2 * |skTwoPt g h ∅ ∅ τ k j| +
        2 * |skTwoPt g h ∅ ∅ τ i k| + |skThreePt g h ∅ ∅ τ i j k| := by
  have hmk := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ k)
  have h1mk : |1 - skMag g h ∅ ∅ τ k ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have ht1 : |(1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j| ≤
      |skTwoPt g h ∅ ∅ τ i j| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right h1mk (abs_nonneg _)
  have ht2 : |2 * skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j| ≤
      2 * |skTwoPt g h ∅ ∅ τ k j| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (by linarith [abs_skMag_le_one g h ∅ ∅ τ i])
      (abs_skMag_le_one g h ∅ ∅ τ k) (abs_nonneg _) zero_le_two).trans_eq (mul_one 2))
      (abs_nonneg _)
  have ht3 : |skTwoPt g h ∅ ∅ τ i k * skTwoPt g h ∅ ∅ τ j k| ≤ 2 * |skTwoPt g h ∅ ∅ τ i k| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_skTwoPt_le g h ∅ ∅ τ j k)
      (abs_nonneg _)).trans_eq (mul_comm _ 2)
  have ht4 : |skMag g h ∅ ∅ τ k * skThreePt g h ∅ ∅ τ i j k| ≤ |skThreePt g h ∅ ∅ τ i j k| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (abs_skMag_le_one g h ∅ ∅ τ k)
      (abs_nonneg _)
  dsimp [skTwoPtBondDeriv]
  linarith [abs_sub ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j)
      (2 * skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j),
    abs_sub ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j -
      2 * skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j)
      (skTwoPt g h ∅ ∅ τ i k * skTwoPt g h ∅ ∅ τ j k),
    abs_sub ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPt g h ∅ ∅ τ i j -
      2 * skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j -
      skTwoPt g h ∅ ∅ τ i k * skTwoPt g h ∅ ∅ τ j k)
      (skMag g h ∅ ∅ τ k * skThreePt g h ∅ ∅ τ i j k)]

private lemma abs_skTapCoeffDeriv_le {N : ℕ} (h : ℝ) (τ : Fin N → Bool)
    (i k j : Fin N) (g : Fin N → Fin N → ℝ) :
    |skTapCoeffDeriv h τ i k j g| ≤
      64 * (|skTwoPt g h ∅ ∅ τ i j| + |skTwoPt g h ∅ ∅ τ k j| +
        |skTwoPt g h ∅ ∅ τ i k| + |skThreePt g h ∅ ∅ τ i j k|) := by
  have hm_bd (a : Fin N) : |skMagBondDeriv h τ i k a g| ≤ 12 := by
    have h1 := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ i)
    have h2 := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ k)
    have h3 := abs_le.mp (abs_skTwoPt_le g h ∅ ∅ τ k a)
    have h4 := abs_le.mp (abs_skTwoPt_le g h ∅ ∅ τ i a)
    have h5 := abs_le.mp (abs_skThreePt_le g h ∅ ∅ τ i k a)
    dsimp [skMagBondDeriv]; rw [abs_le]; constructor <;> nlinarith
  have hd_ik := abs_skTwoPtBondDeriv_le h τ i k j g
  have hd_ki : |skTwoPtBondDeriv h τ k i j g| ≤
      |skTwoPt g h ∅ ∅ τ k j| + 2 * |skTwoPt g h ∅ ∅ τ i j| +
        2 * |skTwoPt g h ∅ ∅ τ i k| + |skThreePt g h ∅ ∅ τ i j k| := by
    have h0 := abs_skTwoPtBondDeriv_le h τ k i j g
    rw [skTwoPt_symm g h ∅ ∅ τ i k, skThreePt_symm_snd_thd g h ∅ ∅ τ k i j,
      skThreePt_symm_fst_snd g h ∅ ∅ τ i k j, skThreePt_symm_snd_thd g h ∅ ∅ τ i j k] at h0
    linarith
  have hmk := abs_le.mp (abs_skMag_le_one g h ∅ ∅ τ k)
  have h1mk : |1 - skMag g h ∅ ∅ τ k ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hmi1 := abs_skMag_le_one g h ∅ ∅ τ i; have hmk1 := abs_skMag_le_one g h ∅ ∅ τ k
  have ht1 : |(-2 * skMag g h ∅ ∅ τ k * skMagBondDeriv h τ i k k g) *
      skTwoPt g h ∅ ∅ τ i j| ≤ 24 * |skTwoPt g h ∅ ∅ τ i j| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul (by linarith) (hm_bd k)
      (abs_nonneg _) zero_le_two).trans (by norm_num)) (abs_nonneg _)
  have ht2 : |(1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPtBondDeriv h τ k i j g| ≤
      |skTwoPtBondDeriv h τ k i j g| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right h1mk (abs_nonneg _)
  have ht3a : |skMagBondDeriv h τ i k i g * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j| ≤
      12 * |skTwoPt g h ∅ ∅ τ k j| := by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right ((mul_le_mul (hm_bd i) hmk1
      (abs_nonneg _) (by norm_num)).trans (by norm_num)) (abs_nonneg _)
  have ht3b : |skMag g h ∅ ∅ τ i * skMagBondDeriv h τ i k k g * skTwoPt g h ∅ ∅ τ k j| ≤
      12 * |skTwoPt g h ∅ ∅ τ k j| := by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right ((mul_le_mul hmi1 (hm_bd k)
      (abs_nonneg _) zero_le_one).trans (by norm_num)) (abs_nonneg _)
  have ht3c : |skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPtBondDeriv h τ i k j g| ≤
      |skTwoPtBondDeriv h τ i k j g| := by
    rw [abs_mul, abs_mul]
    have hp : |skMag g h ∅ ∅ τ i| * |skMag g h ∅ ∅ τ k| ≤ 1 :=
      (mul_le_mul hmi1 hmk1 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    simpa using mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  have ht3 : |2 * (skMagBondDeriv h τ i k i g * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j +
      skMag g h ∅ ∅ τ i * skMagBondDeriv h τ i k k g * skTwoPt g h ∅ ∅ τ k j +
      skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPtBondDeriv h τ i k j g)| ≤
      2 * (24 * |skTwoPt g h ∅ ∅ τ k j| + |skTwoPtBondDeriv h τ i k j g|) := by
    rw [abs_mul, abs_of_nonneg zero_le_two]
    linarith [abs_add_le
      (skMagBondDeriv h τ i k i g * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j +
        skMag g h ∅ ∅ τ i * skMagBondDeriv h τ i k k g * skTwoPt g h ∅ ∅ τ k j)
      (skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPtBondDeriv h τ i k j g),
      abs_add_le (skMagBondDeriv h τ i k i g * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j)
        (skMag g h ∅ ∅ τ i * skMagBondDeriv h τ i k k g * skTwoPt g h ∅ ∅ τ k j)]
  dsimp [skTapCoeffDeriv]
  linarith [abs_nonneg (skTwoPt g h ∅ ∅ τ i j), abs_nonneg (skTwoPt g h ∅ ∅ τ k j),
    abs_nonneg (skTwoPt g h ∅ ∅ τ i k), abs_nonneg (skThreePt g h ∅ ∅ τ i j k),
    abs_sub
      ((-2 * skMag g h ∅ ∅ τ k * skMagBondDeriv h τ i k k g) * skTwoPt g h ∅ ∅ τ i j +
        (1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPtBondDeriv h τ k i j g)
      (2 * (skMagBondDeriv h τ i k i g * skMag g h ∅ ∅ τ k * skTwoPt g h ∅ ∅ τ k j +
        skMag g h ∅ ∅ τ i * skMagBondDeriv h τ i k k g * skTwoPt g h ∅ ∅ τ k j +
        skMag g h ∅ ∅ τ i * skMag g h ∅ ∅ τ k * skTwoPtBondDeriv h τ i k j g)),
    abs_add_le ((-2 * skMag g h ∅ ∅ τ k * skMagBondDeriv h τ i k k g) * skTwoPt g h ∅ ∅ τ i j)
      ((1 - skMag g h ∅ ∅ τ k ^ 2) * skTwoPtBondDeriv h τ k i j g)]

/-- Combined `O(N^{-3/2})` $L^2$ bounds and integrability for the third-order integral-remainder
sums $T_3$ and $T_4$ over $k \notin \{i, j\}$. -/
lemma term_T3_T4_sq_integral_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C₃ C₄ : ℝ, 0 < C₃ ∧ 0 < C₄ ∧
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        let off := (Finset.univ.erase i).erase j
        let g := fun w ↦ skScaledMatrix (fun _ ↦ t) w
        Integrable (fun w ↦ (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, (-1 : ℝ) *
            skTapCoeffDeriv h τ i k j (skBondUpdate (g w) i k (s * g w i k))) ^ 2)
          (skStdMeasure N) ∧
        (∫ w, (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, (-1 : ℝ) *
            skTapCoeffDeriv h τ i k j (skBondUpdate (g w) i k (s * g w i k))) ^ 2
            ∂skStdMeasure N ≤ C₃ / (N : ℝ) ^ (3 / 2 : ℝ)) ∧
        Integrable (fun w ↦ (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) *
            deriv (deriv (fun y' ↦ skTwoPt (skBondUpdate (g w) i k y') h ∅ ∅ τ k j))
              (s * g w i k)) ^ 2) (skStdMeasure N) ∧
        (∫ w, (∑ k ∈ off, (g w i k) ^ 3 * ∫ s in (0 : ℝ)..1, (1 - s) *
            deriv (deriv (fun y' ↦ skTwoPt (skBondUpdate (g w) i k y') h ∅ ∅ τ k j))
              (s * g w i k)) ^ 2 ∂skStdMeasure N ≤ C₄ / (N : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₂, hC₂, hbd₂⟩ := skTwoPt_pow_four_integral_le ht0 ht1
  obtain ⟨C₃p, hC₃p, hbd₃⟩ := skThreePt_pow_four_integral_le ht0 ht1
  obtain ⟨C_dm, hC_dm, hbd_dm⟩ := skDelta_skMag_pow_four_integral_le ht0 ht1
  let Cd3 : ℝ := 64 ^ 4 * 64 * (3 * C₂ + C₃p)
  let Cd4 : ℝ := 72 ^ 4 * 64 * (2 * C₂ + C₃p + C_dm)
  let C₃ : ℝ := √(10395 * (Real.log 2) ^ 6 * Cd3) + 1
  let C₄ : ℝ := √(10395 * (Real.log 2) ^ 6 * Cd4) + 1
  refine ⟨C₃, C₄, by positivity, by positivity, fun N h τ i j hij ↦ ?_⟩
  let off := (Finset.univ.erase i).erase j
  let g (w : SKBond N → ℝ) := skScaledMatrix (fun _ ↦ t) w
  let K₃ (k : Fin N) (w : SKBond N → ℝ) (s : ℝ) : ℝ :=
    skTapCoeffDeriv h τ i k j (skBondUpdate (g w) i k (s * g w i k))
  have hK₃_cont (k : Fin N) (_ : k ∈ off) :
      Continuous (fun p : (SKBond N → ℝ) × ℝ ↦ K₃ k p.1 p.2) :=
    (polyDerivBounded_skTapCoeffDeriv h τ i k j).1.continuous.comp
      (skBondUpdate_mul_continuous (fun _ ↦ t) i k)
  have hK₃_bd (k : Fin N) (_ : k ∈ off) (w : SKBond N → ℝ) (s : ℝ) : |K₃ k w s| ≤ 896 := by
    let g' := skBondUpdate (g w) i k (s * g w i k)
    have hsum : |skTwoPt g' h ∅ ∅ τ i j| + |skTwoPt g' h ∅ ∅ τ k j| +
        |skTwoPt g' h ∅ ∅ τ i k| + |skThreePt g' h ∅ ∅ τ i j k| ≤ 14 := by
      linarith [abs_skTwoPt_le g' h ∅ ∅ τ i j, abs_skTwoPt_le g' h ∅ ∅ τ k j,
        abs_skTwoPt_le g' h ∅ ∅ τ i k, abs_skThreePt_le g' h ∅ ∅ τ i j k]
    exact (abs_skTapCoeffDeriv_le h τ i k j g').trans (by linarith)
  have hK₃_pow4 (k : Fin N) (hk : k ∈ off) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∫ w, (K₃ k w s) ^ 4 ∂skStdMeasure N ≤ Cd3 / (N : ℝ) := by
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    let s' := Function.update (fun _ : SKBond N ↦ t) (skBondOfNe hki) (s ^ 2 * t)
    have hs'_mem := update_const_mem_Icc ht0 (skBondOfNe hki) (mul_nonneg (sq_nonneg s) ht0)
      (mul_le_of_le_one_left ht0 (by nlinarith [hs.1, hs.2]))
    have hint_k : Integrable (fun w ↦ (K₃ k w s) ^ 4) (skStdMeasure N) :=
      integrable_of_cont_bounded_tb
        (((hK₃_cont k hk).comp (continuous_id.prodMk continuous_const)).pow 4)
        (M := 896 ^ 4) fun w ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK₃_bd k hk w s) 4
    have hint2 (a b : Fin N) := integrable_comp_skScaledMatrix_of_polyDerivBounded s'
      ((pdb2 h ∅ ∅ τ a b).pow 4)
    have hint3 := integrable_comp_skScaledMatrix_of_polyDerivBounded s'
      ((pdb3 h ∅ ∅ τ i j k).pow 4)
    have habs4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      have hsq := sq_abs x; linear_combination (|x| ^ 2 + x ^ 2) * hsq
    have him := integral_mono hint_k
      (((((hint2 i j).fun_add (hint2 k j)).fun_add (hint2 i k)).fun_add hint3).const_mul
        (64 ^ 4 * 64))
      fun w ↦ by
        have h0 := abs_skTapCoeffDeriv_le h τ i k j (skBondUpdate (g w) i k (s * g w i k))
        change |K₃ k w s| ≤ _ at h0
        rw [skBondUpdate_mul_skScaledMatrix_eq (fun _ ↦ t) w hki hs.1] at h0
        rw [← habs4 (K₃ k w s)]
        have h4 := pow_le_pow_left₀ (abs_nonneg (K₃ k w s)) h0 4; rw [mul_pow] at h4
        have h4' := h4.trans (mul_le_mul_of_nonneg_left pow4_sum_four_le (by positivity))
        simpa only [habs4, s', mul_assoc] using h4'
    rw [integral_const_mul] at him
    have h4le := integral_add4_le (hint2 i j) (hint2 k j) (hint2 i k) hint3
      (hbd₂ N h hs'_mem ∅ ∅ hij τ) (hbd₂ N h hs'_mem ∅ ∅ hkj τ)
      (hbd₂ N h hs'_mem ∅ ∅ hki.symm τ) (hbd₃ N h hs'_mem ∅ ∅ hij hki.symm hkj.symm τ)
    exact him.trans
      ((mul_le_mul_of_nonneg_left h4le (by positivity)).trans_eq (by dsimp [Cd3]; ring))
  have hb3 := fubini_cs_remainder_sq_le ht0 ht1 hij (M := 896) (C_d := Cd3) (by positivity)
    (by dsimp [Cd3]; positivity) (c := fun _ : ℝ ↦ (-1 : ℝ)) continuous_const
    (fun _ _ ↦ by norm_num) hK₃_cont hK₃_bd hK₃_pow4
  let v (k : Fin N) : Fin N → Fin N → ℝ :=
    fun a b ↦ if (a = i ∧ b = k) ∨ (a = k ∧ b = i) then 1 else 0
  let Φ (k : Fin N) : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦ skTwoPt g' h ∅ ∅ τ k j
  let K₄ (k : Fin N) (w : SKBond N → ℝ) (s : ℝ) : ℝ :=
    deriv (deriv (fun y' ↦ skTwoPt (skBondUpdate (g w) i k y') h ∅ ∅ τ k j)) (s * g w i k)
  have hK₄_eq (k : Fin N) (w : SKBond N → ℝ) (s : ℝ) :
      K₄ k w s = fderiv ℝ (fderiv ℝ (Φ k)) (skBondUpdate (g w) i k (s * g w i k)) (v k) (v k) := by
    have hfun : (fun y' ↦ skTwoPt (skBondUpdate (g w) i k y') h ∅ ∅ τ k j) =
        fun y' ↦ Φ k (skBondUpdate (g w) i k 0 + y' • v k) := funext fun y' ↦ by
      dsimp [Φ, v]; rw [skBondUpdate_eq_zero_add_smul]
    dsimp [K₄]; rw [hfun]
    have hcd : ContDiffAt ℝ 2 (Φ k) (skBondUpdate (g w) i k 0 + (s * g w i k) • v k) :=
      (contDiff_skTwoPt (n := 2) h ∅ ∅ τ k j).contDiffAt
    convert hcd.deriv_deriv_comp_add_smul using 2
    rw [skBondUpdate_eq_zero_add_smul]
  have hK₄_cont (k : Fin N) (_ : k ∈ off) :
      Continuous (fun p : (SKBond N → ℝ) × ℝ ↦ K₄ k p.1 p.2) := by
    simp_rw [hK₄_eq k]
    have hD2 := ((contDiff_skTwoPt (n := 2) h ∅ ∅ τ k j).fderiv_right (m := 1) le_rfl)
      |>.continuous_fderiv one_ne_zero
    exact ((hD2.comp (skBondUpdate_mul_continuous (fun _ ↦ t) i k)).clm_apply
      continuous_const).clm_apply continuous_const
  have hK₄_bd (k : Fin N) (_ : k ∈ off) (w : SKBond N → ℝ) (s : ℝ) : |K₄ k w s| ≤ 26 :=
    abs_deriv_deriv_skTwoPt_bondUpdate_le (g w) h ∅ ∅ i k τ k j (s * g w i k)
  have hK₄_pow4 (k : Fin N) (hk : k ∈ off) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∫ w, (K₄ k w s) ^ 4 ∂skStdMeasure N ≤ Cd4 / (N : ℝ) := by
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    let s' := Function.update (fun _ : SKBond N ↦ t) (skBondOfNe hki) (s ^ 2 * t)
    have hs'_mem := update_const_mem_Icc ht0 (skBondOfNe hki) (mul_nonneg (sq_nonneg s) ht0)
      (mul_le_of_le_one_left ht0 (by nlinarith [hs.1, hs.2]))
    have hint_k : Integrable (fun w ↦ (K₄ k w s) ^ 4) (skStdMeasure N) :=
      integrable_of_cont_bounded_tb
        (((hK₄_cont k hk).comp (continuous_id.prodMk continuous_const)).pow 4)
        (M := 26 ^ 4) fun w ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hK₄_bd k hk w s) 4
    have hint2 (a b : Fin N) := integrable_comp_skScaledMatrix_of_polyDerivBounded s'
      ((pdb2 h ∅ ∅ τ a b).pow 4)
    have hint3 := integrable_comp_skScaledMatrix_of_polyDerivBounded s'
      ((pdb3 h ∅ ∅ τ i j k).pow 4)
    have hint_dm := integrable_comp_skScaledMatrix_of_polyDerivBounded s'
      ((polyDerivBounded_skDelta j (fun τ' ↦ pdbM h {j} ∅ τ' k) τ).pow 4)
    have habs4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      have hsq := sq_abs x; linear_combination (|x| ^ 2 + x ^ 2) * hsq
    have him := integral_mono hint_k
      (((((hint2 i j).fun_add (hint2 j k)).fun_add hint3).fun_add hint_dm).const_mul (72 ^ 4 * 64))
      fun w ↦ by
        have h0 := abs_deriv_deriv_skTwoPt_bondUpdate_of_ne_pair_le
          (skScaledMatrix_symm (fun _ ↦ t) w) h hki.symm hij.symm hkj.symm τ (s * g w i k)
        change |K₄ k w s| ≤ _ at h0
        rw [skBondUpdate_mul_skScaledMatrix_eq (fun _ ↦ t) w hki hs.1] at h0
        rw [← habs4 (K₄ k w s)]
        have h4 := pow_le_pow_left₀ (abs_nonneg (K₄ k w s)) h0 4; rw [mul_pow] at h4
        have h4' := h4.trans (mul_le_mul_of_nonneg_left pow4_sum_four_le (by positivity))
        simpa only [habs4, s', mul_assoc] using h4'
    rw [integral_const_mul] at him
    have h4le := integral_add4_le (hint2 i j) (hint2 j k) hint3 hint_dm
      (hbd₂ N h hs'_mem ∅ ∅ hij τ) (hbd₂ N h hs'_mem ∅ ∅ hkj.symm τ)
      (hbd₃ N h hs'_mem ∅ ∅ hij hki.symm hkj.symm τ)
      (by simpa only [insert_empty_eq] using
        hbd_dm N h hs'_mem ∅ ∅ hkj.symm (notMem_empty j) (notMem_empty j) τ)
    exact him.trans
      ((mul_le_mul_of_nonneg_left h4le (by positivity)).trans_eq (by dsimp [Cd4]; ring))
  have hb4 := fubini_cs_remainder_sq_le ht0 ht1 hij (M := 26) (C_d := Cd4) (by positivity)
    (by dsimp [Cd4]; positivity) (c := fun s : ℝ ↦ 1 - s) (continuous_const.sub continuous_id)
    (fun s hs ↦ by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]) hK₄_cont hK₄_bd hK₄_pow4
  exact ⟨hb3.1, hb3.2.trans (div_le_div_of_nonneg_right (by dsimp [C₃]; linarith) (by positivity)),
    hb4.1, hb4.2.trans (div_le_div_of_nonneg_right (by dsimp [C₄]; linarith) (by positivity))⟩

end DiagonalAndIntegralRemainderTerms

end Papers.arxiv_2102_10178
