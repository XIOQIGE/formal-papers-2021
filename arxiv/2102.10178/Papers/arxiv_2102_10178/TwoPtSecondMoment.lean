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
public import Papers.arxiv_2102_10178.OverlapFixedPoint

import Papers.arxiv_2102_10178.CavityBounds
import Papers.arxiv_2102_10178.CavityRemovalTwoPt
import Papers.arxiv_2102_10178.CorrelationDecayTwoPt
import Papers.arxiv_2102_10178.Derivatives
import Papers.arxiv_2102_10178.HierarchicalMagTAP
import Papers.arxiv_2102_10178.HierarchicalTAP
import Papers.arxiv_2102_10178.OverlapConcentration
import Papers.arxiv_2102_10178.PermutationSymmetry
import Papers.arxiv_2102_10178.PolyBounds
import Papers.arxiv_2102_10178.TwoPtContraction

/-!
# Asymptotic Second Moment of Two-Point Correlations in the SK Model ($t < \log 2$)

High-temperature leading-order asymptotic expansion for the second moment $\mathbb{E}[m_{ij}^2]$ of
off-diagonal two-point correlation functions ($i \neq j$) in the Sherrington–Kirkpatrick (SK)
spin-glass model at $0 \le t < \log 2$, proved under standard Lean axioms via the hierarchical
two-point TAP equation, double Gaussian integration by parts, mixed-moment contraction, Fubini
cavity-field Gaussian identities, $L^p$ overlap concentration, single-site cavity removal, and
site-permutation symmetry.

## Main declarations

- **Single-site cavity Fubini identity and diagonal variance moment**:
  `Papers.arxiv_2102_10178.integral_sech4_cavity_mul_eq_skSech4Mean`,
  `Papers.arxiv_2102_10178.one_sub_skMag_sq_sq_integral_sub_skSech4Mean_le`.
- **Two-point second moment asymptotic**:
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sq_integral_asymptotic`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt`.
- **Arbitrary-probability-space transfers via `HasLaw`**:
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sq_integral_asymptotic_of_hasLaw`,
  `Papers.arxiv_2102_10178.exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt_of_hasLaw`.

## Source correspondence

In `main.tex` (`arXiv:2102.10178`):
- Section 1 (`prop:mij2norm`, `eq:2normmij`, lines 220–223):
  `exists_eps_forall_skTwoPt_sq_integral_asymptotic` (+ `_fixedPt`, `_of_hasLaw`,
  `_fixedPt_of_hasLaw`).
- Section 6 (proof of `prop:mij2norm`, lines 831–899): `integral_sech4_cavity_mul_eq_skSech4Mean`
  (lines 881–886), `one_sub_skMag_sq_sq_integral_sub_skSech4Mean_le` (line 895), and error bounds
  $\Theta_1, \Theta_4, \Theta_5, \Theta_6, \Theta_7$ (lines 832–899).

## Formalization Notes

In `main.tex`, `prop:mij2norm` (`eq:2normmij`, lines 220–223) omits
the off-diagonal hypothesis `i ≠ j` (`m_{ii}^2 = 1` at `t = 0, h = 0`; see
`errata_prop_mij2norm_false_without_ne` in `Papers/arxiv_2102_10178/Errata.lean`). All two-point
second-moment theorems here include `i ≠ j`.
-/

public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset

section BasicAndIntegralHelpers

private noncomputable abbrev skUnif {N : ℕ} (t : ℝ) (w : SKBond N → ℝ) : Fin N → Fin N → ℝ :=
  skScaledMatrix (fun _ ↦ t) w
private noncomputable abbrev skCavField {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ := h + ∑ k ∈ univ.erase i, g i k * skMag g h ∅ {i} τ k
private noncomputable abbrev skCavRowSum {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i j : Fin N)
    (g : Fin N → Fin N → ℝ) : ℝ := ∑ l ∈ univ.erase i, g i l * skTwoPt g h ∅ {i} τ l j

private lemma polyDerivBounded_skCavField {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i : Fin N) :
    PolyDerivBounded (skCavField h τ i) :=
  (polyDerivBounded_const h).add (polyDerivBounded_sum (univ.erase i) fun k _ ↦
    (polyDerivBounded_entry i k).mul (polyDerivBounded_skMag h ∅ {i} τ k))
private lemma polyDerivBounded_skCavRowSum {N : ℕ} (h : ℝ) (τ : Fin N → Bool) (i j : Fin N) :
    PolyDerivBounded (skCavRowSum h τ i j) := polyDerivBounded_sum (univ.erase i) fun l _ ↦
  (polyDerivBounded_entry i l).mul (polyDerivBounded_skTwoPt h ∅ {i} τ l j)

private lemma two_le_of_ne_sm {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 2 ≤ N :=
  Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩)
private lemma log_two_lt_one_sm : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.add_one_lt_exp one_ne_zero])
private lemma div_rpow_le_div_rpow_sm {N : ℕ} (hN : 1 ≤ (N : ℝ)) {C α β : ℝ}
    (hC : 0 ≤ C) (hαβ : α ≤ β) : C / (N : ℝ) ^ β ≤ C / (N : ℝ) ^ α :=
  div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hN) α)
    (Real.rpow_le_rpow_of_exponent_le hN hαβ)

private lemma integrable_of_cont_bd_sm {N : ℕ} {f : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) {M : ℝ} (hbd : ∀ w, |f w| ≤ M) : Integrable f (skStdMeasure N) :=
  (integrable_const M).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hbd w)

private lemma abs_tanh_le_one_sm (x : ℝ) : |Real.tanh x| ≤ 1 :=
  (abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩).le
private lemma abs_one_sub_sq_sq_le_one {a : ℝ} (ha : |a| ≤ 1) : |(1 - a ^ 2) ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]; have ha' := abs_le.mp ha
  nlinarith [sq_nonneg a, show 0 ≤ 1 - a ^ 2 by nlinarith]

private lemma abs_one_sub_sq_sq_sub_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(1 - a ^ 2) ^ 2 - (1 - b ^ 2) ^ 2| ≤ 4 * |a - b| := by
  have ha' := abs_le.mp ha; have hb' := abs_le.mp hb
  have hsum : |b + a| ≤ 2 := (abs_add_le b a).trans (by linarith)
  have hmid : |2 - a ^ 2 - b ^ 2| ≤ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  have hprod : |(b + a) * (2 - a ^ 2 - b ^ 2)| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul hsum hmid (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
  rw [show (1 - a ^ 2) ^ 2 - (1 - b ^ 2) ^ 2 = ((b + a) * (2 - a ^ 2 - b ^ 2)) * (b - a) by ring,
    abs_mul, abs_sub_comm b a]; exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)

private lemma integral_abs_le_sqrt_of_cont_bd_sm {N : ℕ} {X : (SKBond N → ℝ) → ℝ}
    (hX : Continuous X) {M B : ℝ} (hbd : ∀ w, |X w| ≤ M)
    (hsq : ∫ w, (X w) ^ 2 ∂skStdMeasure N ≤ B) : ∫ w, |X w| ∂skStdMeasure N ≤ √B := by
  have hX1 := integrable_of_cont_bd_sm (f := fun w ↦ |X w|) hX.abs (M := M) fun w ↦ by
    rw [abs_of_nonneg (abs_nonneg _)]; exact hbd w
  have hX2 := integrable_of_cont_bd_sm (f := fun w ↦ (X w) ^ 2) (hX.pow 2) (M := M ^ 2) fun w ↦ by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd w) 2
  let m : ℝ := ∫ w, |X w| ∂skStdMeasure N
  have hnn : 0 ≤ ∫ w, (|X w| - m) ^ 2 ∂skStdMeasure N := integral_nonneg fun _ ↦ sq_nonneg _
  have h2m : Integrable (fun w ↦ 2 * m * |X w|) (skStdMeasure N) := hX1.const_mul (2 * m)
  have hsub_int : Integrable (fun w ↦ (X w) ^ 2 - 2 * m * |X w|) (skStdMeasure N) := hX2.sub h2m
  rw [show (fun w ↦ (|X w| - m) ^ 2) = fun w ↦ ((X w) ^ 2 - 2 * m * |X w|) + m ^ 2 from
        funext fun w ↦ by rw [← sq_abs (X w)]; ring,
    integral_add hsub_int (integrable_const (m ^ 2)), integral_sub hX2 h2m, integral_const_mul,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hnn
  exact Real.le_sqrt_of_sq_le (by
    change 0 ≤ ∫ w, (X w) ^ 2 ∂skStdMeasure N - 2 * m * m + m ^ 2 at hnn; linarith)

private lemma abs_integral_one_sub_sq_sq_sub_le {N : ℕ} (hN1 : (1 : ℝ) ≤ N)
    {a b : (SKBond N → ℝ) → ℝ} (ha_cont : Continuous a) (hb_cont : Continuous b)
    (ha_bd : ∀ w, |a w| ≤ 1) (hb_bd : ∀ w, |b w| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hsq : ∫ w, (a w - b w) ^ 2 ∂skStdMeasure N ≤ C / (N : ℝ)) :
    |(∫ w, (1 - (a w) ^ 2) ^ 2 ∂skStdMeasure N) -
      ∫ w, (1 - (b w) ^ 2) ^ 2 ∂skStdMeasure N| ≤ 4 * √C / (N : ℝ) ^ (1 / 4 : ℝ) := by
  have ha_int := integrable_of_cont_bd_sm (f := fun w ↦ (1 - (a w) ^ 2) ^ 2)
    ((continuous_const.sub (ha_cont.pow 2)).pow 2) (M := 1) fun w ↦
      abs_one_sub_sq_sq_le_one (ha_bd w)
  have hb_int := integrable_of_cont_bd_sm (f := fun w ↦ (1 - (b w) ^ 2) ^ 2)
    ((continuous_const.sub (hb_cont.pow 2)).pow 2) (M := 1) fun w ↦
      abs_one_sub_sq_sq_le_one (hb_bd w)
  have hd_bd (w : SKBond N → ℝ) : |a w - b w| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [ha_bd w, hb_bd w])
  have hd_abs_int := integrable_of_cont_bd_sm (f := fun w ↦ |a w - b w|) (ha_cont.sub hb_cont).abs
    (M := 2) fun w ↦ by rw [abs_of_nonneg (abs_nonneg _)]; exact hd_bd w
  have hsub : Integrable (fun w ↦ (1 - (a w) ^ 2) ^ 2 - (1 - (b w) ^ 2) ^ 2) (skStdMeasure N) :=
    ha_int.sub hb_int
  rw [← integral_sub ha_int hb_int]
  have him := integral_mono hsub.abs (hd_abs_int.const_mul 4) fun w ↦
    abs_one_sub_sq_sq_sub_le (ha_bd w) (hb_bd w)
  rw [integral_const_mul] at him
  have hcs := integral_abs_le_sqrt_of_cont_bd_sm (X := fun w ↦ a w - b w) (ha_cont.sub hb_cont)
    hd_bd hsq; rw [Real.sqrt_div hC, Real.sqrt_eq_rpow (N : ℝ)] at hcs
  have h14 := hcs.trans
    (div_rpow_le_div_rpow_sm hN1 (Real.sqrt_nonneg _) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))
  exact (abs_integral_le_integral_abs.trans him).trans
    ((mul_le_mul_of_nonneg_left h14 (by norm_num)).trans_eq (by ring))

private lemma integral_abs_mul_le_sqrt_of_sq_le_sm {N : ℕ} {f g : (SKBond N → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun w ↦ (f w) ^ 2) (skStdMeasure N))
    (hg2 : Integrable (fun w ↦ (g w) ^ 2) (skStdMeasure N)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIf : ∫ w, (f w) ^ 2 ∂skStdMeasure N ≤ A) (hIg : ∫ w, (g w) ^ 2 ∂skStdMeasure N ≤ B) :
    ∫ w, |f w| * |g w| ∂skStdMeasure N ≤ √(A * B) := by
  have hdom : Integrable (fun w ↦ (1 / 2 : ℝ) * ((f w) ^ 2 + (g w) ^ 2)) (skStdMeasure N) :=
    (hf2.add hg2).const_mul (1 / 2 : ℝ)
  have hfg : Integrable (fun w ↦ |f w| * |g w|) (skStdMeasure N) :=
    hdom.mono' (hf.abs.mul hg.abs).measurable.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (|f w| - |g w|), sq_abs (f w), sq_abs (g w)])
  let sA : ℝ := √A; let sB : ℝ := √B
  have hsA : 0 < sA := Real.sqrt_pos.mpr hA; have hsB : 0 < sB := Real.sqrt_pos.mpr hB
  let c : ℝ := sB / sA; have hc_pos : 0 < c := div_pos hsB hsA
  have hpt (w : SKBond N → ℝ) :
      |f w| * |g w| ≤ (1 / 2 : ℝ) * (c * (f w) ^ 2 + c⁻¹ * (g w) ^ 2) := by
    have hnn : 0 ≤ (sB * |f w| - sA * |g w|) ^ 2 / (sA * sB) :=
      div_nonneg (sq_nonneg _) (mul_pos hsA hsB).le
    have hid : c * (f w) ^ 2 + c⁻¹ * (g w) ^ 2 - 2 * (|f w| * |g w|) =
        (sB * |f w| - sA * |g w|) ^ 2 / (sA * sB) := by
      rw [← sq_abs (f w), ← sq_abs (g w)]; dsimp [c]; field_simp [hsA.ne', hsB.ne']; ring
    linarith
  have hc_f : Integrable (fun w ↦ c * (f w) ^ 2) (skStdMeasure N) := hf2.const_mul c
  have hci_g : Integrable (fun w ↦ c⁻¹ * (g w) ^ 2) (skStdMeasure N) := hg2.const_mul c⁻¹
  have hsum_c : Integrable (fun w ↦ c * (f w) ^ 2 + c⁻¹ * (g w) ^ 2) (skStdMeasure N) :=
    hc_f.add hci_g
  have him := integral_mono hfg (hsum_c.const_mul (1 / 2 : ℝ)) hpt
  rw [integral_const_mul, integral_add hc_f hci_g, integral_const_mul, integral_const_mul] at him
  have hcA : c * A = √(A * B) := by rw [Real.sqrt_mul hA.le]; calc
    c * A = (√B / √A) * (√A * √A) := by rw [Real.mul_self_sqrt hA.le]
    _ = √A * √B := by field_simp [hsA.ne']
  have hciB : c⁻¹ * B = √(A * B) := by rw [Real.sqrt_mul hA.le]; calc
    c⁻¹ * B = (√A / √B) * (√B * √B) := by
      rw [show c⁻¹ = √A / √B from inv_div sB sA, Real.mul_self_sqrt hB.le]
    _ = √A * √B := by field_simp [hsB.ne']
  exact him.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hIf hc_pos.le)
      (mul_le_mul_of_nonneg_left hIg (inv_nonneg.mpr hc_pos.le))) (by positivity)).trans_eq
    (by rw [hcA, hciB]; ring))

private lemma abs_integral_sq_sub_sq_poly_le_sm {N : ℕ} (hNpos : (0 : ℝ) < N)
    {s : SKBond N → ℝ} {f₀ u₀ : (Fin N → Fin N → ℝ) → ℝ}
    (hf_pdb : PolyDerivBounded f₀) (hu_pdb : PolyDerivBounded u₀)
    {ε C_diff C₁ C₂ : ℝ} (hCd : 0 < C_diff) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hIdiff : ∫ w, (f₀ (skScaledMatrix s w) - u₀ (skScaledMatrix s w)) ^ 2
      ∂skStdMeasure N ≤ C_diff / (N : ℝ) ^ (1 + 2 * ε))
    (hIf : ∫ w, (f₀ (skScaledMatrix s w)) ^ 2 ∂skStdMeasure N ≤ C₁ / (N : ℝ))
    (hIu : ∫ w, (u₀ (skScaledMatrix s w)) ^ 2 ∂skStdMeasure N ≤ C₂ / (N : ℝ)) :
    |(∫ w, (f₀ (skScaledMatrix s w)) ^ 2 ∂skStdMeasure N) -
      ∫ w, (u₀ (skScaledMatrix s w)) ^ 2 ∂skStdMeasure N| ≤
      √(2 * C_diff * (C₁ + C₂)) / (N : ℝ) ^ (1 + ε) := by
  let f : (SKBond N → ℝ) → ℝ := fun w ↦ f₀ (skScaledMatrix s w)
  let u : (SKBond N → ℝ) → ℝ := fun w ↦ u₀ (skScaledMatrix s w)
  have hf : Continuous f := hf_pdb.continuous.comp (continuous_skScaledMatrix s)
  have hu : Continuous u := hu_pdb.continuous.comp (continuous_skScaledMatrix s)
  have hf2 : Integrable (fun w ↦ (f w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s hf_pdb.sq
  have hu2 : Integrable (fun w ↦ (u w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s hu_pdb.sq
  have hdiff2 : Integrable (fun w ↦ (f w - u w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s (hf_pdb.sub hu_pdb).sq
  have hsum2 : Integrable (fun w ↦ (f w + u w) ^ 2) (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s (hf_pdb.add hu_pdb).sq
  have h2f : Integrable (fun w ↦ 2 * (f w) ^ 2) (skStdMeasure N) := hf2.const_mul 2
  have h2u : Integrable (fun w ↦ 2 * (u w) ^ 2) (skStdMeasure N) := hu2.const_mul 2
  have h2fu : Integrable (fun w ↦ 2 * (f w) ^ 2 + 2 * (u w) ^ 2) (skStdMeasure N) := h2f.add h2u
  have hIsum : ∫ w, (f w + u w) ^ 2 ∂skStdMeasure N ≤ 2 * (C₁ / (N : ℝ)) + 2 * (C₂ / (N : ℝ)) := by
    have him := integral_mono hsum2 h2fu fun w ↦ by dsimp only; nlinarith [sq_nonneg (f w - u w)]
    rw [integral_add h2f h2u, integral_const_mul, integral_const_mul] at him
    exact him.trans (add_le_add (mul_le_mul_of_nonneg_left hIf zero_le_two)
      (mul_le_mul_of_nonneg_left hIu zero_le_two))
  have hcs : |(∫ w, (f w) ^ 2 ∂skStdMeasure N) - ∫ w, (u w) ^ 2 ∂skStdMeasure N| ≤
      √((C_diff / (N : ℝ) ^ (1 + 2 * ε)) * (2 * (C₁ / (N : ℝ)) + 2 * (C₂ / (N : ℝ)))) := by
    rw [← integral_sub hf2 hu2]
    have heq : (∫ w, |(f w) ^ 2 - (u w) ^ 2| ∂skStdMeasure N) =
        ∫ w, |f w - u w| * |f w + u w| ∂skStdMeasure N :=
      integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [← abs_mul]; congr 1; ring)
    exact (abs_integral_le_integral_abs.trans_eq heq).trans
      (integral_abs_mul_le_sqrt_of_sq_le_sm (f := fun w ↦ f w - u w) (g := fun w ↦ f w + u w)
        (hf.sub hu) (hf.add hu) hdiff2 hsum2 (by positivity) (by positivity) hIdiff hIsum)
  have hNexp : (N : ℝ) ^ (1 + 2 * ε) * (N : ℝ) = ((N : ℝ) ^ (1 + ε)) ^ 2 := by
    have h1 : (N : ℝ) ^ (1 + 2 * ε) * (N : ℝ) = (N : ℝ) ^ (2 + 2 * ε) := by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hNpos]; congr 1; ring
    have h2 : ((N : ℝ) ^ (1 + ε)) ^ 2 = (N : ℝ) ^ (2 + 2 * ε) := by
      rw [← Real.rpow_two ((N : ℝ) ^ (1 + ε)), ← Real.rpow_mul hNpos.le]; congr 1; ring
    exact h1.trans h2.symm
  have hprod_eq : (C_diff / (N : ℝ) ^ (1 + 2 * ε)) * (2 * (C₁ / (N : ℝ)) + 2 * (C₂ / (N : ℝ))) =
      (2 * C_diff * (C₁ + C₂)) / ((N : ℝ) ^ (1 + ε)) ^ 2 := by
    rw [show 2 * (C₁ / (N : ℝ)) + 2 * (C₂ / (N : ℝ)) = (2 * (C₁ + C₂)) / (N : ℝ) by ring,
      div_mul_div_comm, hNexp]; ring
  exact hcs.trans_eq (by rw [hprod_eq, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)])

private lemma integral_mul_le_rpow_of_young_sm {N : ℕ} {a b : (SKBond N → ℝ) → ℝ}
    (ha_nn : ∀ w, 0 ≤ a w) (hb_nn : ∀ w, 0 ≤ b w) {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (hab_int : Integrable (fun w ↦ a w * b w) (skStdMeasure N))
    (hap_int : Integrable (fun w ↦ a w ^ p) (skStdMeasure N))
    (hbq_int : Integrable (fun w ↦ b w ^ q) (skStdMeasure N)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hIa : ∫ w, a w ^ p ∂skStdMeasure N ≤ A) (hIb : ∫ w, b w ^ q ∂skStdMeasure N ≤ B) :
    ∫ w, a w * b w ∂skStdMeasure N ≤ A ^ (1 / p) * B ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos; have hq_pos : 0 < q := hpq.symm.pos
  let sA : ℝ := A ^ (1 / p); let sB : ℝ := B ^ (1 / q)
  have hsA : 0 < sA := Real.rpow_pos_of_pos hA _; have hsB : 0 < sB := Real.rpow_pos_of_pos hB _
  have hsA_pow : sA ^ p = A := by
    dsimp [sA]; rw [← Real.rpow_mul hA.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hsB_pow : sB ^ q = B := by
    dsimp [sB]; rw [← Real.rpow_mul hB.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hpt (w : SKBond N → ℝ) :
      a w * b w ≤ (sA * sB) * ((1 / (p * A)) * a w ^ p + (1 / (q * B)) * b w ^ q) := by
    have hy := Real.young_inequality_of_nonneg (div_nonneg (ha_nn w) hsA.le)
      (div_nonneg (hb_nn w) hsB.le) hpq
    rw [Real.div_rpow (ha_nn w) hsA.le, hsA_pow, Real.div_rpow (hb_nn w) hsB.le, hsB_pow,
      div_mul_div_comm] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (mul_pos hsA hsB).le
    rw [mul_div_cancel₀ _ (mul_pos hsA hsB).ne'] at hmul
    exact hmul.trans_eq (by field_simp [hp_pos.ne', hq_pos.ne', hA.ne', hB.ne'])
  have ha_c : Integrable (fun w ↦ (1 / (p * A)) * a w ^ p) (skStdMeasure N) :=
    hap_int.const_mul (1 / (p * A))
  have hb_c : Integrable (fun w ↦ (1 / (q * B)) * b w ^ q) (skStdMeasure N) :=
    hbq_int.const_mul (1 / (q * B))
  have hsum_c : Integrable (fun w ↦ (1 / (p * A)) * a w ^ p + (1 / (q * B)) * b w ^ q)
      (skStdMeasure N) := ha_c.add hb_c
  have him := integral_mono hab_int (hsum_c.const_mul (sA * sB)) hpt
  rw [integral_const_mul, integral_add ha_c hb_c, integral_const_mul, integral_const_mul] at him
  have hsum_inv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have h1 : (1 / (p * A)) * ∫ w, a w ^ p ∂skStdMeasure N ≤ 1 / p :=
    (mul_le_mul_of_nonneg_left hIa (by positivity)).trans_eq (by field_simp [hp_pos.ne', hA.ne'])
  have h2 : (1 / (q * B)) * ∫ w, b w ^ q ∂skStdMeasure N ≤ 1 / q :=
    (mul_le_mul_of_nonneg_left hIb (by positivity)).trans_eq (by field_simp [hq_pos.ne', hB.ne'])
  exact him.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (mul_pos hsA hsB).le).trans_eq
    (by rw [hsum_inv, mul_one]))

private lemma continuous_skOverlapMeanOff_sm {N : ℕ} (t h : ℝ) (B : Finset (Fin N)) :
    Continuous (fun w : SKBond N → ℝ ↦ skOverlapMeanOff (skUnif t w) h B) := by classical
  have hg : Continuous (fun g : Fin N → Fin N → ℝ ↦ skOverlapMeanOff g h B) := by
    simp_rw [funext fun g ↦ skOverlapMeanOff_def g h B]
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
    by_cases hk : k ∈ B
    · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]
      exact (contDiff_skMag (n := 0) h ∅ B (fun _ ↦ true) k).continuous.pow 2
  exact hg.comp (continuous_skScaledMatrix (fun _ ↦ t))

end BasicAndIntegralHelpers

section FubiniSech4Cavity

private lemma skZeroRow_skUnif_eq_of_off {N : ℕ} (t : ℝ) {i : Fin N} {w₁ w₂ : SKBond N → ℝ}
    (hw : ∀ e : SKBond N, e.1.1 ≠ i ∧ e.1.2 ≠ i → w₁ e = w₂ e) :
    skZeroRow (skUnif t w₁) i = skZeroRow (skUnif t w₂) i := by
  ext x y; simp only [skZeroRow_def]; split_ifs with h0
  · rfl
  · push Not at h0; simp only [skUnif, skScaledMatrix_def]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [skSymMatrix_lt _ hxy, skSymMatrix_lt _ hxy, hw ⟨(x, y), hxy⟩ ⟨h0.1, h0.2⟩]
    · simp
    · rw [skSymMatrix_gt _ hyx, skSymMatrix_gt _ hyx, hw ⟨(y, x), hyx⟩ ⟨h0.2, h0.1⟩]

private lemma cavity_erase_split_identities {N : ℕ} (t h : ℝ) (τ : Fin N → Bool) (i : Fin N)
    (w₁ : {e : SKBond N // e.1.1 = i ∨ e.1.2 = i} → ℝ)
    (w₂ : {e : SKBond N // ¬ (e.1.1 = i ∨ e.1.2 = i)} → ℝ) :
    let p : SKBond N → Prop := fun e ↦ e.1.1 = i ∨ e.1.2 = i
    let wfull : ({e // p e} → ℝ) → ({e // ¬ p e} → ℝ) → SKBond N → ℝ :=
      fun u₁ u₂ e ↦ if he : p e then u₁ ⟨e, he⟩ else u₂ ⟨e, he⟩
    let other : SKBond N → Fin N := fun e ↦ if e.1.1 = i then e.1.2 else e.1.1
    (∑ k ∈ univ.erase i,
        skUnif t (wfull w₁ w₂) i k * skMag (skUnif t (wfull w₁ w₂)) h ∅ {i} τ k) =
      (∑ e : {e : SKBond N // p e},
        (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ {i} τ (other e.1)) * w₁ e) ∧
    √(∑ e : {e : SKBond N // p e},
        (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ {i} τ (other e.1)) ^ 2) =
      √(t * skOverlapMeanOff (skUnif t (wfull 0 w₂)) h {i}) := by
  classical
  intro p wfull other
  have hw_off : ∀ e : SKBond N, e.1.1 ≠ i ∧ e.1.2 ≠ i → wfull w₁ w₂ e = wfull 0 w₂ e :=
    fun e hne ↦ by have hnp : ¬ p e := fun hp ↦ hp.elim hne.1 hne.2; dsimp only [wfull]; simp [hnp]
  have hzr := skZeroRow_skUnif_eq_of_off t hw_off
  have hmag_eq (k : Fin N) :
      skMag (skUnif t (wfull w₁ w₂)) h ∅ {i} τ k = skMag (skUnif t (wfull 0 w₂)) h ∅ {i} τ k := by
    rw [← skMag_zeroRow_of_mem_right _ h (notMem_empty i) (mem_singleton_self i), hzr,
      skMag_zeroRow_of_mem_right _ h (notMem_empty i) (mem_singleton_self i)]
  let fwd : ∀ k ∈ univ.erase i, {e : SKBond N // p e} := fun k hk ↦
    ⟨skBondOfNe (Finset.ne_of_mem_erase hk), skBondOfNe_touches (Finset.ne_of_mem_erase hk)⟩
  have hbwd_mem : ∀ e ∈ (univ : Finset {e : SKBond N // p e}), other e.1 ∈ univ.erase i :=
    fun e _ ↦ by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩; dsimp only [other]
      rcases e.2 with h1 | h2
      · simp [h1, h1 ▸ e.1.2.ne']
      · simp [h2 ▸ e.1.2.ne]
  have hleft_inv : ∀ k (hk : k ∈ univ.erase i), other (fwd k hk).1 = k := fun k hk ↦ by
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    dsimp only [other, fwd]; rw [skBondOfNe_def]; by_cases hik : i < k <;> simp [hik, hki]
  have hright_inv : ∀ (e : {e : SKBond N // p e}) (he : e ∈ (univ : Finset {e : SKBond N // p e})),
      fwd (other e.1) (hbwd_mem e he) = e := fun e _ ↦ by
    apply Subtype.ext; dsimp only [fwd, other]
    rcases e.2 with h1 | h2
    · have hlt : i < e.1.1.2 := h1 ▸ e.1.2
      simp only [h1, ↓reduceIte, skBondOfNe_def, hlt, ↓reduceDIte]
      exact Subtype.ext (Prod.ext h1.symm rfl)
    · have hne : e.1.1.1 ≠ i := h2 ▸ e.1.2.ne; have hnlt : ¬(i < e.1.1.1) := h2 ▸ e.1.2.asymm
      simp only [hne, ↓reduceIte, skBondOfNe_def, hnlt, ↓reduceDIte]
      exact Subtype.ext (Prod.ext rfl h2.symm)
  refine ⟨Finset.sum_bij' (fun k hk ↦ fwd k hk) (fun e _ ↦ other e.1)
      (fun _ _ ↦ Finset.mem_univ _) hbwd_mem hleft_inv hright_inv fun k hk ↦ ?_, ?_⟩
  · have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have htouch : p (skBondOfNe hki) := skBondOfNe_touches hki
    have hg : skUnif t (wfull w₁ w₂) i k = √(t / N) * w₁ (fwd k hk) := by
      rw [skUnif, skScaledMatrix_def, skSymMatrix_skBondOfNe _ hki]
      dsimp only [wfull, fwd]; simp only [htouch, ↓reduceDIte]
    rw [hg, hmag_eq k, hleft_inv k hk]; dsimp only [fwd]; ring
  · have hsum_sq : (∑ e : {e : SKBond N // p e},
          (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ {i} τ (other e.1)) ^ 2) =
        ∑ k ∈ univ.erase i, (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ {i} τ k) ^ 2 :=
      Finset.sum_bij' (fun e _ ↦ other e.1) (fun k hk ↦ fwd k hk) hbwd_mem
        (fun _ _ ↦ Finset.mem_univ _) hright_inv hleft_inv fun _ _ ↦ rfl
    have hS : (∑ k ∈ univ.erase i, (√(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ {i} τ k) ^ 2) =
        (√(t / N)) ^ 2 * ∑ k : Fin N, if k ∈ ({i} : Finset (Fin N)) then 0
          else (skMag (skUnif t (wfull 0 w₂)) h ∅ {i} (fun _ ↦ true) k) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]; congr 1
      rw [show univ.erase i = univ.filter (fun k ↦ k ≠ i) by ext k; simp, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k = i
      · simp [hk]
      · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte, mem_singleton, skMag_def,
          skExpect_empty_left _ h {i} τ (fun _ ↦ true)]
    rw [hsum_sq, hS]
    rcases le_or_gt 0 t with ht | ht
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
      rw [Real.sq_sqrt (div_nonneg ht hNpos.le), skOverlapMeanOff_def]
      congr 1; field_simp [hNpos.ne']
    · have htN : t / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.le (Nat.cast_nonneg N)
      have hprod : t * skOverlapMeanOff (skUnif t (wfull 0 w₂)) h {i} ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ht.le (skOverlapMeanOff_mem_Icc _ h {i}).1
      rw [Real.sqrt_eq_zero'.mpr htN, zero_pow two_ne_zero, zero_mul, Real.sqrt_zero,
        Real.sqrt_eq_zero'.mpr hprod]

/-- Fubini Gaussian expectation identity for a single-site cavity field multiplied by any bounded
measurable observable `G` independent of the disorder bonds touching site `i`: integrating out row
`i` turns `(1 - tanh(F_i)^2)^2` into `skSech4Mean t h` evaluated at the cavity overlap
`skOverlapMeanOff ... {i}`. -/
theorem integral_sech4_cavity_mul_eq_skSech4Mean {N : ℕ} (t h : ℝ) (τ : Fin N → Bool) (i : Fin N)
    {G : (SKBond N → ℝ) → ℝ} (hGm : Measurable G) {M : ℝ} (hGb : ∀ w, |G w| ≤ M)
    (hG_indep : ∀ w₁ w₂ : SKBond N → ℝ,
      (∀ e : SKBond N, e.1.1 ≠ i ∧ e.1.2 ≠ i → w₁ e = w₂ e) → G w₁ = G w₂) :
    ∫ w, G w * (1 - Real.tanh (h + ∑ k ∈ Finset.univ.erase i,
      skScaledMatrix (fun _ ↦ t) w i k *
        skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ k) ^ 2) ^ 2 ∂skStdMeasure N =
      ∫ w, G w * skSech4Mean t h
        (skOverlapMeanOff (skScaledMatrix (fun _ ↦ t) w) h {i}) ∂skStdMeasure N := by
  classical
  let p : SKBond N → Prop := fun e ↦ e.1.1 = i ∨ e.1.2 = i
  let wfull : ({e // p e} → ℝ) → ({e // ¬ p e} → ℝ) → SKBond N → ℝ :=
    fun u₁ u₂ e ↦ if he : p e then u₁ ⟨e, he⟩ else u₂ ⟨e, he⟩
  let μ₁ : Measure ({e : SKBond N // p e} → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hF_cont : Continuous (fun w : SKBond N → ℝ ↦ skCavField h τ i (skUnif t w)) :=
    (polyDerivBounded_skCavField h τ i).continuous.comp (continuous_skScaledMatrix (fun _ ↦ t))
  have hsech_bd (x : ℝ) : |(1 - Real.tanh x ^ 2) ^ 2| ≤ 1 :=
    abs_one_sub_sq_sq_le_one (abs_tanh_le_one_sm x)
  have hLHS_int : Integrable (fun w ↦
      G w * (1 - Real.tanh (skCavField h τ i (skUnif t w)) ^ 2) ^ 2) (skStdMeasure N) :=
    (integrable_const M).mono'
      (hGm.mul (((continuous_const.sub ((Real.continuous_tanh.comp hF_cont).pow 2)).pow 2)
        |>.measurable)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg (G w)) (hsech_bd _)).trans (hGb w))
  have hm_rhs : Measurable (fun w ↦ G w * skSech4Mean t h (skOverlapMeanOff (skUnif t w) h {i})) :=
    hGm.mul ((continuous_skSech4Mean t h).comp (continuous_skOverlapMeanOff_sm t h {i})).measurable
  have hRHS_int : Integrable
      (fun w ↦ G w * skSech4Mean t h (skOverlapMeanOff (skUnif t w) h {i})) (skStdMeasure N) :=
    (integrable_const M).mono' hm_rhs.aestronglyMeasurable (ae_of_all _ fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (skSech4Mean_nonneg t h _)]
      exact (mul_le_of_le_one_right (abs_nonneg (G w)) (skSech4Mean_le_one t h _)).trans (hGb w))
  change ∫ w, G w * (1 - Real.tanh (skCavField h τ i (skUnif t w)) ^ 2) ^ 2 ∂skStdMeasure N =
    ∫ w, G w * skSech4Mean t h (skOverlapMeanOff (skUnif t w) h {i}) ∂skStdMeasure N
  rw [skStdMeasure_def, integral_pi_gaussian_split p hLHS_int,
    integral_pi_gaussian_split p hRHS_int]
  refine integral_congr_ae (ae_of_all _ fun w₂ ↦ ?_)
  have hw_off (w₁ : {e // p e} → ℝ) :
      ∀ e : SKBond N, e.1.1 ≠ i ∧ e.1.2 ≠ i → wfull w₁ w₂ e = wfull 0 w₂ e := fun e hne ↦ by
    have hnp : ¬ p e := fun hp ↦ hp.elim hne.1 hne.2; dsimp only [wfull]; simp [hnp]
  have hG_eq (w₁ : {e // p e} → ℝ) : G (wfull w₁ w₂) = G (wfull 0 w₂) := hG_indep _ _ (hw_off w₁)
  have hq_eq (w₁ : {e // p e} → ℝ) : skOverlapMeanOff (skUnif t (wfull w₁ w₂)) h {i} =
      skOverlapMeanOff (skUnif t (wfull 0 w₂)) h {i} := by
    have hzr := skZeroRow_skUnif_eq_of_off t (hw_off w₁)
    simp only [skOverlapMeanOff_def]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rfl
    · rw [← skMag_zeroRow_of_mem_right _ h (notMem_empty i) (mem_singleton_self i), hzr,
        skMag_zeroRow_of_mem_right _ h (notMem_empty i) (mem_singleton_self i)]
  let other : SKBond N → Fin N := fun e ↦ if e.1.1 = i then e.1.2 else e.1.1
  let c : {e : SKBond N // p e} → ℝ := fun e ↦
    √(t / N) * skMag (skUnif t (wfull 0 w₂)) h ∅ {i} τ (other e.1)
  have hL : (∫ w₁ : {e // p e} → ℝ, G (wfull w₁ w₂) *
        (1 - Real.tanh (skCavField h τ i (skUnif t (wfull w₁ w₂))) ^ 2) ^ 2 ∂μ₁) =
      G (wfull 0 w₂) * ∫ w₁ : {e // p e} → ℝ,
        (1 - Real.tanh (h + ∑ e : {e // p e}, c e * w₁ e) ^ 2) ^ 2 ∂μ₁ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w₁ ↦ by
      dsimp only [skCavField]; rw [hG_eq w₁, (cavity_erase_split_identities t h τ i w₁ w₂).1])
  have hR : (∫ w₁ : {e // p e} → ℝ,
      G (wfull w₁ w₂) * skSech4Mean t h (skOverlapMeanOff (skUnif t (wfull w₁ w₂)) h {i}) ∂μ₁) =
      G (wfull 0 w₂) * skSech4Mean t h (skOverlapMeanOff (skUnif t (wfull 0 w₂)) h {i}) := by
    rw [show (fun w₁ : {e // p e} → ℝ ↦ G (wfull w₁ w₂) *
          skSech4Mean t h (skOverlapMeanOff (skUnif t (wfull w₁ w₂)) h {i})) =
        fun _ ↦ G (wfull 0 w₂) * skSech4Mean t h (skOverlapMeanOff (skUnif t (wfull 0 w₂)) h {i})
        from funext fun w₁ ↦ by rw [hG_eq w₁, hq_eq w₁],
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hgauss : (∫ w₁ : {e // p e} → ℝ,
      (1 - Real.tanh (h + ∑ e : {e // p e}, c e * w₁ e) ^ 2) ^ 2 ∂μ₁) =
      skSech4Mean t h (skOverlapMeanOff (skUnif t (wfull 0 w₂)) h {i}) := by
    have hψm : Measurable (fun x : ℝ ↦ (1 - Real.tanh (h + x) ^ 2) ^ 2) :=
      ((continuous_const.sub ((Real.continuous_tanh.comp
        (continuous_const.add continuous_id)).pow 2)).pow 2).measurable
    rw [integral_fintype_sum_comp_eq_sqrt c hψm ⟨1, fun x ↦ hsech_bd (h + x)⟩,
      (cavity_erase_split_identities t h τ i 0 w₂).2, ← skSech4Mean_eq_one_sub_tanh_sq]
  change (∫ w₁ : {e // p e} → ℝ, G (wfull w₁ w₂) *
      (1 - Real.tanh (skCavField h τ i (skUnif t (wfull w₁ w₂))) ^ 2) ^ 2 ∂μ₁) =
    ∫ w₁ : {e // p e} → ℝ,
      G (wfull w₁ w₂) * skSech4Mean t h (skOverlapMeanOff (skUnif t (wfull w₁ w₂)) h {i}) ∂μ₁
  rw [hL, hR, hgauss]

private lemma integral_abs_tapOverlap_sub_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht_lt1 : t < 1)
    (h : ℝ) (i : Fin N) {C : ℝ} (hC : 0 ≤ C)
    (hconc : ∫ w, |skTapOverlap t h - skOverlapMeanOff (skUnif t w) h {i}| ^ (2 : ℝ)
      ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 / 2 : ℝ)) :
    ∫ w, |skTapOverlap t h - skOverlapMeanOff (skUnif t w) h {i}| ∂skStdMeasure N ≤
      √C / (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have hq_mem := skTapOverlap_mem_Icc ht0 ht_lt1 h
  have hqOff_cont := continuous_skOverlapMeanOff_sm (N := N) t h {i}
  have hq_bd (w : SKBond N → ℝ) : |skTapOverlap t h - skOverlapMeanOff (skUnif t w) h {i}| ≤ 1 := by
    have hm := skOverlapMeanOff_mem_Icc (skUnif t w) h {i}
    exact abs_le.mpr ⟨by linarith [hq_mem.1, hm.2], by linarith [hq_mem.2, hm.1]⟩
  have hconc2 : ∫ w, (skTapOverlap t h - skOverlapMeanOff (skUnif t w) h {i}) ^ 2
      ∂skStdMeasure N ≤ C / (N : ℝ) ^ (1 / 2 : ℝ) := by
    simpa only [Real.rpow_two, sq_abs] using hconc
  have hcs := integral_abs_le_sqrt_of_cont_bd_sm
    (X := fun w ↦ skTapOverlap t h - skOverlapMeanOff (skUnif t w) h {i})
    (continuous_const.sub hqOff_cont) hq_bd hconc2
  rw [Real.sqrt_div hC, show √((N : ℝ) ^ (1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 4 : ℝ) by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num] at hcs; exact hcs

/-- Quantitative $O(N^{-1/4})$ convergence of $\mathbb{E}[(1 - m_j^2)^2]$ to the fourth hyperbolic
secant Gaussian mean `skSech4Mean t h (skTapOverlap t h)` for $0 \le t < \log 2$. -/
theorem one_sub_skMag_sq_sq_integral_sub_skSech4Mean_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) (j : Fin N),
      |(∫ w, (1 - skMag (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ j ^ 2) ^ 2 ∂skStdMeasure N) -
        skSech4Mean t h (skTapOverlap t h)| ≤ C / (N : ℝ) ^ (1 / 4 : ℝ) := by
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_sm
  obtain ⟨C₁, hC₁, htap1⟩ := skMag_sub_tanh_cavity_sq_integral_le ht0 ht1
  obtain ⟨C₂, hC₂, hconc⟩ := skOverlapMeanOff_singleton_sub_skTapOverlap_rpow_integral_le ht0 ht1
  refine ⟨4 * √C₁ + 8 * √C₂, by positivity, fun N h τ j ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Fin.pos j)
  let mj : (SKBond N → ℝ) → ℝ := fun w ↦ skMag (skUnif t w) h ∅ ∅ τ j
  let thj : (SKBond N → ℝ) → ℝ := fun w ↦ Real.tanh (skCavField h τ j (skUnif t w))
  have hmj_cont : Continuous mj :=
    (contDiff_skMag (n := 0) h ∅ ∅ τ j).continuous.comp (continuous_skScaledMatrix (fun _ ↦ t))
  have hthj_cont : Continuous thj := Real.continuous_tanh.comp
    ((polyDerivBounded_skCavField h τ j).continuous.comp (continuous_skScaledMatrix (fun _ ↦ t)))
  have hstep1 := abs_integral_one_sub_sq_sq_sub_le hN1 hmj_cont hthj_cont
    (fun w ↦ abs_skMag_le_one (skUnif t w) h ∅ ∅ τ j) (fun _ ↦ abs_tanh_le_one_sm _)
    hC₁.le (htap1 N h τ j)
  let q := skTapOverlap t h
  let qOff : (SKBond N → ℝ) → ℝ := fun w ↦ skOverlapMeanOff (skUnif t w) h {j}
  have hfub : ∫ w, (1 - (thj w) ^ 2) ^ 2 ∂skStdMeasure N =
      ∫ w, skSech4Mean t h (qOff w) ∂skStdMeasure N := by
    simpa only [one_mul] using integral_sech4_cavity_mul_eq_skSech4Mean t h τ j
      (G := fun _ ↦ (1 : ℝ)) measurable_const (M := 1) (fun _ ↦ by norm_num) (fun _ _ _ ↦ rfl)
  have hstep2 : |(∫ w, skSech4Mean t h (qOff w) ∂skStdMeasure N) - skSech4Mean t h q| ≤
      8 * √C₂ / (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hq_mem := skTapOverlap_mem_Icc ht0 ht_lt1 h
    have hqOff_cont := continuous_skOverlapMeanOff_sm (N := N) t h {j}
    have hS_int := integrable_of_cont_bd_sm (f := fun w ↦ skSech4Mean t h (qOff w))
      ((continuous_skSech4Mean t h).comp hqOff_cont) (M := 1) fun _ ↦ by
        rw [abs_of_nonneg (skSech4Mean_nonneg t h _)]; exact skSech4Mean_le_one t h _
    have hq_abs_int := integrable_of_cont_bd_sm (f := fun w ↦ |q - qOff w|)
      (continuous_const.sub hqOff_cont).abs (M := 1) fun w ↦ by
        rw [abs_of_nonneg (abs_nonneg _)]; have hm := skOverlapMeanOff_mem_Icc (skUnif t w) h {j}
        exact abs_le.mpr ⟨by linarith [hq_mem.1, hm.2], by linarith [hq_mem.2, hm.1]⟩
    rw [show skSech4Mean t h q = ∫ _ : SKBond N → ℝ, skSech4Mean t h q ∂skStdMeasure N by
      simp [measureReal_def], ← integral_sub hS_int (integrable_const _)]
    have hS_sub : Integrable (fun w ↦ skSech4Mean t h (qOff w) - skSech4Mean t h q)
        (skStdMeasure N) := hS_int.sub (integrable_const _)
    have him := integral_mono hS_sub.abs (hq_abs_int.const_mul 8) fun w ↦ by
      have hlip := abs_skSech4Mean_sub_le ht0 h
        (skOverlapMeanOff_mem_Icc (skUnif t w) h {j}).1 hq_mem.1
      rw [abs_sub_comm (qOff w) q] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    rw [integral_const_mul] at him
    have hcs := integral_abs_tapOverlap_sub_le ht0 ht_lt1 h j hC₂.le
      (hconc N h j (p := (2 : ℝ)) le_rfl)
    exact (abs_integral_le_integral_abs.trans him).trans
      ((mul_le_mul_of_nonneg_left hcs (by norm_num)).trans_eq (by ring))
  rw [← hfub] at hstep2
  exact (abs_sub_le _ (∫ w, (1 - (thj w) ^ 2) ^ 2 ∂skStdMeasure N) _).trans
    ((add_le_add hstep1 hstep2).trans_eq (by ring))

end FubiniSech4Cavity

section DoubleIBPAndContraction

private noncomputable def sech4Fn (y : ℝ) : ℝ := (1 - Real.tanh y ^ 2) ^ 2
private noncomputable def sech4Deriv1 (y : ℝ) : ℝ := -4 * Real.tanh y * (1 - Real.tanh y ^ 2) ^ 2
private noncomputable def sech4Deriv2 (y : ℝ) : ℝ :=
  (1 - Real.tanh y ^ 2) ^ 2 * (20 * Real.tanh y ^ 2 - 4)

private lemma hasDerivAt_sech4Fn (y : ℝ) : HasDerivAt sech4Fn (sech4Deriv1 y) y := by
  unfold sech4Fn sech4Deriv1
  refine (((hasDerivAt_const y (1 : ℝ)).sub ((Real.hasDerivAt_tanh y).pow 2)).pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, ← Real.one_sub_tanh_sq,
    Pi.sub_apply, Pi.pow_apply]; ring

private lemma hasDerivAt_sech4Deriv1 (y : ℝ) : HasDerivAt sech4Deriv1 (sech4Deriv2 y) y := by
  have heq : sech4Deriv1 = fun u ↦ (-4 * Real.tanh u) * sech4Fn u := funext fun _ ↦ rfl; rw [heq]
  have h1 : HasDerivAt (fun u ↦ -4 * Real.tanh u) (-4 * (1 - Real.tanh y ^ 2)) y :=
    ((Real.hasDerivAt_tanh y).const_mul (-4)).congr_deriv (by rw [← Real.one_sub_tanh_sq])
  refine (h1.mul (hasDerivAt_sech4Fn y)).congr_deriv ?_
  unfold sech4Fn sech4Deriv1 sech4Deriv2; ring

private lemma hasDerivAt_comp_affine {f : ℝ → ℝ} {f' a b y₀ : ℝ} (hf : HasDerivAt f f' a) :
    HasDerivAt (fun y ↦ f (a + (y - y₀) * b)) (f' * b) y₀ := by
  have hg : HasDerivAt (fun y ↦ a + (y - y₀) * b) b y₀ := by
    simpa using (((hasDerivAt_id y₀).sub_const y₀).mul_const b).const_add a
  have hf₀ : HasDerivAt f f' (a + (y₀ - y₀) * b) := by
    simpa only [sub_self, zero_mul, add_zero] using hf
  exact hf₀.comp y₀ hg

private lemma abs_sech4Deriv2_le (y : ℝ) : |sech4Deriv2 y| ≤ 16 := by
  unfold sech4Deriv2; let u : ℝ := Real.tanh y ^ 2; have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 1 := by have ht := abs_le.mp (abs_tanh_le_one_sm y); dsimp [u]; nlinarith
  have h1 : |(1 - u) ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have h2 : |20 * u - 4| ≤ 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |(1 - u) ^ 2 * (20 * u - 4)| ≤ 16; rw [abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 16)

private lemma polyDerivBounded_sech4Fn : PolyDerivBounded sech4Fn :=
  ((polyDerivBounded_const 1).sub polyDerivBounded_tanh.sq).sq
private lemma polyDerivBounded_sech4Deriv1 : PolyDerivBounded sech4Deriv1 :=
  (polyDerivBounded_tanh.smul (-4)).mul polyDerivBounded_sech4Fn
private lemma polyDerivBounded_sech4Deriv2 : PolyDerivBounded sech4Deriv2 :=
  polyDerivBounded_sech4Fn.mul ((polyDerivBounded_tanh.sq.smul 20).sub (polyDerivBounded_const 4))

private lemma skBondUpdate_cavity_const {N : ℕ} {g : Fin N → Fin N → ℝ}
    (hsym : ∀ a b, g b a = g a b) (h : ℝ) (τ : Fin N → Bool) {i l : Fin N} (hli : l ≠ i) (y : ℝ) :
    (∀ k : Fin N, skMag (skBondUpdate g i l y) h ∅ {i} τ k = skMag g h ∅ {i} τ k) ∧
    (∀ k j : Fin N, skTwoPt (skBondUpdate g i l y) h ∅ {i} τ k j = skTwoPt g h ∅ {i} τ k j) ∧
    skCavField h τ i (skBondUpdate g i l y) =
      skCavField h τ i g + (y - g i l) * skMag g h ∅ {i} τ l ∧
    ∀ j : Fin N, skCavRowSum h τ i j (skBondUpdate g i l y) =
      skCavRowSum h τ i j g + (y - g i l) * skTwoPt g h ∅ {i} τ l j := by
  have hi_mem : i ∈ ({i} : Finset (Fin N)) \ ∅ :=
    mem_sdiff.mpr ⟨mem_singleton_self i, notMem_empty i⟩
  have hmag (k : Fin N) : skMag (skBondUpdate g i l y) h ∅ {i} τ k = skMag g h ∅ {i} τ k :=
    (skMag_bondUpdate_of_mem_right g h hli.symm (Or.inl hi_mem) τ k y).trans <| by
      have h1 := skMag_bondUpdate_of_mem_right g h hli.symm (Or.inl hi_mem) τ k (g i l)
      rw [skBondUpdate_apply_self hsym i l] at h1; exact h1.symm
  have h2pt (k j : Fin N) :
      skTwoPt (skBondUpdate g i l y) h ∅ {i} τ k j = skTwoPt g h ∅ {i} τ k j :=
    (skTwoPt_bondUpdate_of_mem_right g h hli.symm (Or.inl hi_mem) τ k j y).trans <| by
      have h1 := skTwoPt_bondUpdate_of_mem_right g h hli.symm (Or.inl hi_mem) τ k j (g i l)
      rw [skBondUpdate_apply_self hsym i l] at h1; exact h1.symm
  have hentry (k : Fin N) (hk : k ∈ univ.erase i) :
      skBondUpdate g i l y i k = g i k + if k = l then y - g i l else 0 := by
    have hki : k ≠ i := Finset.ne_of_mem_erase hk; rw [skBondUpdate_def]; by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, hli.symm, hki]
  have hl_mem : l ∈ univ.erase i := Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩
  refine ⟨hmag, h2pt, ?_, fun j ↦ ?_⟩
  · dsimp only [skCavField]
    have hsum : (∑ k ∈ univ.erase i,
          skBondUpdate g i l y i k * skMag (skBondUpdate g i l y) h ∅ {i} τ k) =
        (∑ k ∈ univ.erase i, g i k * skMag g h ∅ {i} τ k) +
          ∑ k ∈ univ.erase i, if k = l then (y - g i l) * skMag g h ∅ {i} τ k else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hmag k, hentry k hk]; split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq' _ l, ite_eq_left_iff.mpr (fun h ↦ (h hl_mem).elim)]; ring
  · dsimp only [skCavRowSum]
    have hsum : (∑ k ∈ univ.erase i,
          skBondUpdate g i l y i k * skTwoPt (skBondUpdate g i l y) h ∅ {i} τ k j) =
        (∑ k ∈ univ.erase i, g i k * skTwoPt g h ∅ {i} τ k j) +
          ∑ k ∈ univ.erase i, if k = l then (y - g i l) * skTwoPt g h ∅ {i} τ k j else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [h2pt k j, hentry k hk]; split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq' _ l, ite_eq_left_iff.mpr (fun h ↦ (h hl_mem).elim)]

private lemma integral_cavity_sech4_rowSum_sq_eq {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (h : ℝ) (τ : Fin N → Bool) (i j : Fin N) :
    ∫ w, sech4Fn (skCavField h τ i (skUnif t w)) *
        (skCavRowSum h τ i j (skUnif t w)) ^ 2 ∂skStdMeasure N =
      ∫ w, t * sech4Fn (skCavField h τ i (skUnif t w)) *
          ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2)
          ∂skStdMeasure N +
        ∫ w, t ^ 2 * sech4Deriv2 (skCavField h τ i (skUnif t w)) *
          ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
            skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2
          ∂skStdMeasure N := by
  let s : SKBond N → ℝ := fun _ ↦ t; have hs : ∀ e : SKBond N, 0 ≤ s e := fun _ ↦ ht0
  let F := skCavField h τ i; let S := skCavRowSum h τ i j
  have hF_pdb := polyDerivBounded_skCavField h τ i
  have hS_pdb := polyDerivBounded_skCavRowSum h τ i j
  let M_ij : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    ∑ l ∈ univ.erase i, skMag g h ∅ {i} τ l * skTwoPt g h ∅ {i} τ l j
  have hM_pdb : PolyDerivBounded M_ij := polyDerivBounded_sum (univ.erase i) fun l _ ↦
    (polyDerivBounded_skMag h ∅ {i} τ l).mul (polyDerivBounded_skTwoPt h ∅ {i} τ l j)
  let H1 (l : Fin N) : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    skTwoPt g h ∅ {i} τ l j * sech4Fn (F g) * S g
  have hH1_pdb (l : Fin N) : PolyDerivBounded (H1 l) :=
    ((polyDerivBounded_skTwoPt h ∅ {i} τ l j).mul
      (polyDerivBounded_sech4Fn.scalar_comp hF_pdb)).mul hS_pdb
  have hH1_deriv {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b) {l : Fin N} (hli : l ≠ i) :
      deriv (fun y ↦ H1 l (skBondUpdate g i l y)) (g i l) =
        sech4Fn (F g) * (skTwoPt g h ∅ {i} τ l j) ^ 2 +
          sech4Deriv1 (F g) * (skMag g h ∅ {i} τ l * skTwoPt g h ∅ {i} τ l j) * S g := by
    have hc := skBondUpdate_cavity_const hsym h τ hli
    have hfun : (fun y ↦ H1 l (skBondUpdate g i l y)) = fun y ↦
        skTwoPt g h ∅ {i} τ l j * sech4Fn (F g + (y - g i l) * skMag g h ∅ {i} τ l) *
          (S g + (y - g i l) * skTwoPt g h ∅ {i} τ l j) :=
      funext fun y ↦ by dsimp [H1, F, S]; rw [(hc y).2.1 l j, (hc y).2.2.1, (hc y).2.2.2 j]
    rw [hfun]
    have hdS : HasDerivAt (fun y ↦ S g + (y - g i l) * skTwoPt g h ∅ {i} τ l j)
        (skTwoPt g h ∅ {i} τ l j) (g i l) := by
      simpa using (((hasDerivAt_id (g i l)).sub_const (g i l)).mul_const
        (skTwoPt g h ∅ {i} τ l j)).const_add (S g)
    have hd_sech := hasDerivAt_comp_affine (b := skMag g h ∅ {i} τ l) (y₀ := g i l)
      (hasDerivAt_sech4Fn (F g))
    exact (((hd_sech.const_mul (skTwoPt g h ∅ {i} τ l j)).mul hdS).congr_deriv
      (by simp only [sub_self, zero_mul, add_zero]; ring)).deriv
  let H2 (l : Fin N) : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    skTwoPt g h ∅ {i} τ l j * M_ij g * sech4Deriv1 (F g)
  have hH2_pdb (l : Fin N) : PolyDerivBounded (H2 l) :=
    ((polyDerivBounded_skTwoPt h ∅ {i} τ l j).mul hM_pdb).mul
      (polyDerivBounded_sech4Deriv1.scalar_comp hF_pdb)
  have hH2_deriv {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b) {l : Fin N} (hli : l ≠ i) :
      deriv (fun y ↦ H2 l (skBondUpdate g i l y)) (g i l) =
        sech4Deriv2 (F g) * M_ij g * (skMag g h ∅ {i} τ l * skTwoPt g h ∅ {i} τ l j) := by
    have hc := skBondUpdate_cavity_const hsym h τ hli
    have hM_const (y : ℝ) : M_ij (skBondUpdate g i l y) = M_ij g :=
      Finset.sum_congr rfl fun k _ ↦ by rw [(hc y).1 k, (hc y).2.1 k j]
    have hfun : (fun y ↦ H2 l (skBondUpdate g i l y)) = fun y ↦
        (skTwoPt g h ∅ {i} τ l j * M_ij g) *
          sech4Deriv1 (F g + (y - g i l) * skMag g h ∅ {i} τ l) :=
      funext fun y ↦ by dsimp [H2, F]; rw [(hc y).2.1 l j, hM_const y, (hc y).2.2.1]
    rw [hfun]
    have hd_s1 := hasDerivAt_comp_affine (b := skMag g h ∅ {i} τ l) (y₀ := g i l)
      (hasDerivAt_sech4Deriv1 (F g))
    exact ((hd_s1.const_mul (skTwoPt g h ∅ {i} τ l j * M_ij g)).congr_deriv (by ring)).deriv
  have hlhs_expand : ∫ w, sech4Fn (F (skUnif t w)) * (S (skUnif t w)) ^ 2 ∂skStdMeasure N =
      ∑ l ∈ univ.erase i,
        ∫ w, skScaledMatrix s w i l * H1 l (skScaledMatrix s w) ∂skStdMeasure N := by
    rw [← integral_finsetSum (univ.erase i) fun l _ ↦
      integrable_comp_skScaledMatrix_of_polyDerivBounded s
        ((polyDerivBounded_entry i l).mul (hH1_pdb l))]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only [H1, skUnif, s]
    rw [show sech4Fn (F (skScaledMatrix (fun _ ↦ t) w)) * (S (skScaledMatrix (fun _ ↦ t) w)) ^ 2 =
        (∑ l ∈ univ.erase i,
          skScaledMatrix (fun _ ↦ t) w i l * skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ {i} τ l j) *
        (sech4Fn (F (skScaledMatrix (fun _ ↦ t) w)) * S (skScaledMatrix (fun _ ↦ t) w)) by
      dsimp only [S, skCavRowSum]; ring, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hibp1 (l : Fin N) (hl : l ∈ univ.erase i) :
      ∫ w, skScaledMatrix s w i l * H1 l (skScaledMatrix s w) ∂skStdMeasure N =
        (t / N) * ∫ w, sech4Fn (F (skScaledMatrix s w)) *
            (skTwoPt (skScaledMatrix s w) h ∅ {i} τ l j) ^ 2 ∂skStdMeasure N +
          (t / N) * ∫ w, sech4Deriv1 (F (skScaledMatrix s w)) *
            (skMag (skScaledMatrix s w) h ∅ {i} τ l * skTwoPt (skScaledMatrix s w) h ∅ {i} τ l j) *
            S (skScaledMatrix s w) ∂skStdMeasure N := by
    have hli : l ≠ i := Finset.ne_of_mem_erase hl
    rw [integral_skScaledMatrix_entry_mul_of_polyDerivBounded hs hli (hH1_pdb l),
      skSymMatrix_skBondOfNe s hli]
    have ha_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
      ((polyDerivBounded_sech4Fn.scalar_comp hF_pdb).mul
        ((polyDerivBounded_skTwoPt h ∅ {i} τ l j).sq))
    have hb_int := integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_sech4Deriv1.scalar_comp hF_pdb).mul
        ((polyDerivBounded_skMag h ∅ {i} τ l).mul
          (polyDerivBounded_skTwoPt h ∅ {i} τ l j))).mul hS_pdb)
    rw [integral_congr_ae (ae_of_all _ fun w ↦ hH1_deriv (skScaledMatrix_symm s w) hli),
      integral_add ha_int hb_int]; dsimp [s]; ring
  change ∫ w, sech4Fn (F (skUnif t w)) * (S (skUnif t w)) ^ 2 ∂skStdMeasure N = _
  rw [hlhs_expand, Finset.sum_congr rfl hibp1, Finset.sum_add_distrib, ← mul_sum, ← mul_sum]
  have hpart1 : (t / N) * (∑ l ∈ univ.erase i, ∫ w, sech4Fn (F (skScaledMatrix s w)) *
        (skTwoPt (skScaledMatrix s w) h ∅ {i} τ l j) ^ 2 ∂skStdMeasure N) =
      ∫ w, t * sech4Fn (F (skUnif t w)) *
        ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2)
        ∂skStdMeasure N := by
    rw [← integral_finsetSum (univ.erase i) (fun l _ ↦
        integrable_comp_skScaledMatrix_of_polyDerivBounded s
          ((polyDerivBounded_sech4Fn.scalar_comp hF_pdb).mul
            ((polyDerivBounded_skTwoPt h ∅ {i} τ l j).sq))), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [s, skUnif]; rw [← mul_sum]; ring)
  have hpart2_mid : (∑ l ∈ univ.erase i, ∫ w, sech4Deriv1 (F (skScaledMatrix s w)) *
        (skMag (skScaledMatrix s w) h ∅ {i} τ l * skTwoPt (skScaledMatrix s w) h ∅ {i} τ l j) *
        S (skScaledMatrix s w) ∂skStdMeasure N) = ∑ l₂ ∈ univ.erase i,
        ∫ w, skScaledMatrix s w i l₂ * H2 l₂ (skScaledMatrix s w) ∂skStdMeasure N := by
    rw [← integral_finsetSum (univ.erase i) (fun l _ ↦
        integrable_comp_skScaledMatrix_of_polyDerivBounded s
          (((polyDerivBounded_sech4Deriv1.scalar_comp hF_pdb).mul
            ((polyDerivBounded_skMag h ∅ {i} τ l).mul
              (polyDerivBounded_skTwoPt h ∅ {i} τ l j))).mul hS_pdb)),
      ← integral_finsetSum (univ.erase i) (fun l₂ _ ↦
        integrable_comp_skScaledMatrix_of_polyDerivBounded s
          ((polyDerivBounded_entry i l₂).mul (hH2_pdb l₂)))]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    calc ∑ l ∈ univ.erase i, sech4Deriv1 (F (skScaledMatrix s w)) *
            (skMag (skScaledMatrix s w) h ∅ {i} τ l * skTwoPt (skScaledMatrix s w) h ∅ {i} τ l j) *
            S (skScaledMatrix s w)
        = (sech4Deriv1 (F (skScaledMatrix s w)) * M_ij (skScaledMatrix s w)) * ∑ l₂ ∈ univ.erase i,
            skScaledMatrix s w i l₂ * skTwoPt (skScaledMatrix s w) h ∅ {i} τ l₂ j := by
          dsimp only [M_ij, S, skCavRowSum]; rw [← sum_mul, ← mul_sum]
      _ = ∑ l₂ ∈ univ.erase i, skScaledMatrix s w i l₂ * H2 l₂ (skScaledMatrix s w) := by
          rw [mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [H2]; ring
  have hibp2 (l₂ : Fin N) (hl₂ : l₂ ∈ univ.erase i) :
      ∫ w, skScaledMatrix s w i l₂ * H2 l₂ (skScaledMatrix s w) ∂skStdMeasure N =
        (t / N) * ∫ w, sech4Deriv2 (F (skScaledMatrix s w)) * M_ij (skScaledMatrix s w) *
          (skMag (skScaledMatrix s w) h ∅ {i} τ l₂ *
            skTwoPt (skScaledMatrix s w) h ∅ {i} τ l₂ j) ∂skStdMeasure N := by
    have hl₂i : l₂ ≠ i := Finset.ne_of_mem_erase hl₂
    rw [integral_skScaledMatrix_entry_mul_of_polyDerivBounded hs hl₂i (hH2_pdb l₂),
      skSymMatrix_skBondOfNe s hl₂i]
    congr 1; exact integral_congr_ae (ae_of_all _ fun w ↦ hH2_deriv (skScaledMatrix_symm s w) hl₂i)
  have hpart2 : (t / N) * (∑ l ∈ univ.erase i, ∫ w, sech4Deriv1 (F (skScaledMatrix s w)) *
        (skMag (skScaledMatrix s w) h ∅ {i} τ l * skTwoPt (skScaledMatrix s w) h ∅ {i} τ l j) *
        S (skScaledMatrix s w) ∂skStdMeasure N) =
      ∫ w, t ^ 2 * sech4Deriv2 (F (skUnif t w)) *
        ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
          skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2
        ∂skStdMeasure N := by
    rw [hpart2_mid, Finset.sum_congr rfl hibp2, ← mul_sum,
      ← integral_finsetSum (univ.erase i) (fun l₂ _ ↦
        integrable_comp_skScaledMatrix_of_polyDerivBounded s
          (((polyDerivBounded_sech4Deriv2.scalar_comp hF_pdb).mul hM_pdb).mul
            ((polyDerivBounded_skMag h ∅ {i} τ l₂).mul
              (polyDerivBounded_skTwoPt h ∅ {i} τ l₂ j)))),
      ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      dsimp only [s, skUnif, M_ij]; rw [← mul_sum]; ring)
  rw [hpart1, hpart2]

private lemma abs_integral_skTwoPt_sq_sub_sech4_cavity_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        |(∫ w, (skTwoPt (skUnif t w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N) -
          ∫ w, t * sech4Fn (skCavField h τ i (skUnif t w)) *
            ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2)
            ∂skStdMeasure N| ≤ C / (N : ℝ) ^ (1 + ε) := by
  have ht_le1 : t ≤ 1 := (ht1.trans log_two_lt_one_sm).le
  obtain ⟨ε_tap, hε_tap, hbd_tap⟩ :=
    exists_eps_forall_skTwoPt_sub_tanh_cavity_sq_integral_le ht0 ht1
  obtain ⟨C_2pt, hC_2pt, hbd_2pt⟩ := skTwoPt_sq_integral_le ht0 ht1
  obtain ⟨C_row, hC_row, hbd_row⟩ := cavity_twoPt_row_sum_sq_integral_le ht0 ht1
  obtain ⟨ε_mix, hε_mix, hbd_mix⟩ := skMag_mul_skTwoPt_cavity_avg_sq_integral_le ht0 ht1
  refine ⟨min (ε_tap / 2) ε_mix, lt_min (half_pos hε_tap) hε_mix, fun ε hε ↦ ?_⟩
  have h2ε : 2 * ε ∈ Set.Ioo (0 : ℝ) ε_tap :=
    ⟨by linarith [hε.1], by have := hε.2.trans_le (min_le_left _ _); linarith⟩
  obtain ⟨C_tap, hC_tap, h_tap⟩ := hbd_tap (2 * ε) h2ε
  obtain ⟨C_mix, hC_mix, h_mix⟩ := hbd_mix ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩
  let C : ℝ := √(2 * C_tap * (C_2pt + C_row)) + 16 * C_mix
  refine ⟨C, by dsimp [C]; positivity, fun N h τ i j hij ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := by have := two_le_of_ne_sm hij; exact_mod_cast (by omega : 0 < N)
  let s : SKBond N → ℝ := fun _ ↦ t
  have hF_pdb := polyDerivBounded_skCavField h τ i
  have hS_pdb := polyDerivBounded_skCavRowSum h τ i j
  let u₀ : (Fin N → Fin N → ℝ) → ℝ := fun g ↦
    (1 - Real.tanh (skCavField h τ i g) ^ 2) * skCavRowSum h τ i j g
  have hu_pdb : PolyDerivBounded u₀ :=
    ((polyDerivBounded_const 1).sub ((polyDerivBounded_tanh.scalar_comp hF_pdb).sq)).mul hS_pdb
  have hf_pdb := polyDerivBounded_skTwoPt h ∅ ∅ τ i j
  have hIu : ∫ w, (u₀ (skScaledMatrix s w)) ^ 2 ∂skStdMeasure N ≤ C_row / (N : ℝ) := by
    have him := integral_mono (integrable_comp_skScaledMatrix_of_polyDerivBounded s hu_pdb.sq)
      (integrable_comp_skScaledMatrix_of_polyDerivBounded s hS_pdb.sq) fun w ↦ by
        dsimp only [u₀]; rw [mul_pow]
        have h1 := abs_one_sub_sq_sq_le_one
          (abs_tanh_le_one_sm (skCavField h τ i (skScaledMatrix s w)))
        rw [abs_of_nonneg (sq_nonneg _)] at h1; exact mul_le_of_le_one_left (sq_nonneg _) h1
    exact him.trans (hbd_row N h τ i j)
  have htheta1 := abs_integral_sq_sub_sq_poly_le_sm hNpos hf_pdb hu_pdb hC_tap hC_2pt hC_row
    (h_tap N h τ hij) (hbd_2pt N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ ∅ hij τ) hIu
  have hu2_eq : ∫ w, (u₀ (skScaledMatrix s w)) ^ 2 ∂skStdMeasure N =
      ∫ w, sech4Fn (skCavField h τ i (skUnif t w)) *
        (skCavRowSum h τ i j (skUnif t w)) ^ 2 ∂skStdMeasure N :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [u₀, sech4Fn, s, skUnif]; ring)
  rw [hu2_eq, integral_cavity_sech4_rowSum_sq_eq ht0 h τ i j] at htheta1
  have hrem_bd : |∫ w, t ^ 2 * sech4Deriv2 (skCavField h τ i (skUnif t w)) *
        ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
          skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2
        ∂skStdMeasure N| ≤ (16 * C_mix) / (N : ℝ) ^ (1 + ε) := by
    let avg_pdb : PolyDerivBounded (fun g ↦
        (N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, skMag g h ∅ {i} τ l * skTwoPt g h ∅ {i} τ l j) :=
      (polyDerivBounded_sum (univ.erase i) fun l _ ↦
        (polyDerivBounded_skMag h ∅ {i} τ l).mul (polyDerivBounded_skTwoPt h ∅ {i} τ l j)).smul
        (N : ℝ)⁻¹
    have hint_rem := integrable_comp_skScaledMatrix_of_polyDerivBounded s
      (((polyDerivBounded_sech4Deriv2.scalar_comp hF_pdb).smul (t ^ 2)).mul avg_pdb.sq)
    have hint_avg := integrable_comp_skScaledMatrix_of_polyDerivBounded s avg_pdb.sq
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
    have him := integral_mono hint_rem.abs (hint_avg.const_mul 16) fun w ↦ by
      dsimp only [s, skUnif]
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (sq_nonneg ((N : ℝ)⁻¹ * _))]
      have hcoef : t ^ 2 * |sech4Deriv2 (skCavField h τ i (skScaledMatrix (fun _ ↦ t) w))| ≤ 16 :=
        (mul_le_mul ht2_le1 (abs_sech4Deriv2_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 16)
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    rw [integral_const_mul] at him
    have him' := abs_integral_le_integral_abs.trans (by simpa only [s, skUnif] using him)
    exact him'.trans
      ((mul_le_mul_of_nonneg_left (h_mix N h τ hij) (by norm_num)).trans_eq (by ring))
  let I_f := ∫ w, (skTwoPt (skUnif t w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N
  let I_main := ∫ w, t * sech4Fn (skCavField h τ i (skUnif t w)) *
    ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2) ∂skStdMeasure N
  let I_rem := ∫ w, t ^ 2 * sech4Deriv2 (skCavField h τ i (skUnif t w)) *
    ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
      skMag (skUnif t w) h ∅ {i} τ l * skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 ∂skStdMeasure N
  have htri : |I_f - I_main| ≤ |I_f - (I_main + I_rem)| + |I_rem| := by
    rw [show I_f - I_main = (I_f - (I_main + I_rem)) + I_rem by ring]; exact abs_add_le _ _
  exact htri.trans ((add_le_add htheta1 hrem_bd).trans_eq (by dsimp [C]; ring))

end DoubleIBPAndContraction

section OverlapConcentrationAndCavityReplacement

private lemma abs_integral_sech4_cavity_sub_skSech4Mean_mul_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        |(∫ w, t * sech4Fn (skCavField h τ i (skUnif t w)) *
            ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2)
              ∂skStdMeasure N) -
          t * skSech4Mean t h (skTapOverlap t h) *
            ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2)
              ∂skStdMeasure N| ≤ C / (N : ℝ) ^ (1 + ε) := by
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_sm
  obtain ⟨ε_dec, hε_dec, hbd_dec⟩ := exists_eps_forall_skTwoPt_rpow_integral_le ht0 ht1
  obtain ⟨C_q, hC_q, hbd_q⟩ := skOverlapMeanOff_singleton_sub_skTapOverlap_rpow_integral_le ht0 ht1
  let δ₀ : ℝ := min (ε_dec / 2) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hε_dec) (by norm_num)
  have hδ₀_lt : δ₀ < ε_dec := (min_le_left _ _).trans_lt (half_lt_self hε_dec)
  have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C_m, hC_m, h_m⟩ := hbd_dec δ₀ ⟨hδ₀_pos, hδ₀_lt⟩
  let p : ℝ := (2 + δ₀) / 2; let q' : ℝ := (2 + δ₀) / δ₀
  have hp2_ne : (2 + δ₀ : ℝ) ≠ 0 := by linarith
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq'_ge2 : 2 ≤ q' := by dsimp [q']; rw [le_div_iff₀ hδ₀_pos]; linarith
  have hpq' : Real.HolderConjugate p q' :=
    ⟨by dsimp [p, q']; rw [inv_one]; field_simp [hδ₀_pos.ne'], by dsimp [p]; linarith, by linarith⟩
  let η₀ : ℝ := δ₀ / (2 * (2 + δ₀)); have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  let C_yh : ℝ := C_m ^ (1 / p) * C_q ^ (1 / q')
  have hCyh_pos : 0 < C_yh := mul_pos (Real.rpow_pos_of_pos hC_m _) (Real.rpow_pos_of_pos hC_q _)
  refine ⟨min η₀ (1 / 4), lt_min hη₀_pos (by norm_num), fun ε hε ↦ ?_⟩
  have hε_η : ε ≤ η₀ := hε.2.le.trans (min_le_left _ _)
  have hε_4 : ε ≤ 1 / 4 := hε.2.le.trans (min_le_right _ _)
  let C : ℝ := 8 * √C_q + 8 * C_yh; refine ⟨C, by dsimp [C]; positivity, fun N h τ i j hij ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Fin.pos i)
  have hNpos : (0 : ℝ) < N := by positivity
  let q_fp : ℝ := skTapOverlap t h; have hq_mem := skTapOverlap_mem_Icc ht0 ht_lt1 h
  let qOff : (SKBond N → ℝ) → ℝ := fun w ↦ skOverlapMeanOff (skUnif t w) h {i}
  have hqOff_cont := continuous_skOverlapMeanOff_sm (N := N) t h {i}
  let G_i : (SKBond N → ℝ) → ℝ := fun w ↦
    (N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2
  have h2pt_cont (l : Fin N) : Continuous (fun w ↦ skTwoPt (skUnif t w) h ∅ {i} τ l j) :=
    (contDiff_skTwoPt (n := 0) h ∅ {i} τ l j).continuous.comp
      (continuous_skScaledMatrix (fun _ ↦ t))
  have hGi_cont : Continuous G_i :=
    continuous_const.mul (continuous_finsetSum _ fun l _ ↦ (h2pt_cont l).pow 2)
  have hGi_nn (w : SKBond N → ℝ) : 0 ≤ G_i w :=
    mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hGi_bd (w : SKBond N → ℝ) : |G_i w| ≤ 4 := by
    rw [abs_of_nonneg (hGi_nn w)]
    have hcard : ((univ.erase i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ (univ.erase i)).trans_eq (Fintype.card_fin N)
    have hsum : ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 ≤ (N : ℝ) * 4 :=
      (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ)) fun l _ ↦ by
        nlinarith [abs_le.mp (abs_skTwoPt_le (skUnif t w) h ∅ {i} τ l j)]).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard (by norm_num))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)).trans_eq
      (by field_simp [hNpos.ne'])
  have hGi_indep : ∀ w₁ w₂ : SKBond N → ℝ,
      (∀ e : SKBond N, e.1.1 ≠ i ∧ e.1.2 ≠ i → w₁ e = w₂ e) → G_i w₁ = G_i w₂ := fun w₁ w₂ hw ↦ by
    have hzr := skZeroRow_skUnif_eq_of_off t hw; dsimp only [G_i]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [← skTwoPt_zeroRow_of_mem_right _ h (notMem_empty i) (mem_singleton_self i), hzr,
        skTwoPt_zeroRow_of_mem_right _ h (notMem_empty i) (mem_singleton_self i)]
  have hfub : ∫ w, t * sech4Fn (skCavField h τ i (skUnif t w)) * G_i w ∂skStdMeasure N =
      t * ∫ w, G_i w * skSech4Mean t h (qOff w) ∂skStdMeasure N := by
    rw [show ∫ w, t * sech4Fn (skCavField h τ i (skUnif t w)) * G_i w ∂skStdMeasure N =
          t * ∫ w, G_i w * (1 - Real.tanh (skCavField h τ i (skUnif t w)) ^ 2) ^ 2
            ∂skStdMeasure N by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [sech4Fn]; ring),
      integral_sech4_cavity_mul_eq_skSech4Mean t h τ i hGi_cont.measurable hGi_bd hGi_indep]
  change |(∫ w, t * sech4Fn (skCavField h τ i (skUnif t w)) * G_i w ∂skStdMeasure N) -
    t * skSech4Mean t h q_fp * ∫ w, G_i w ∂skStdMeasure N| ≤ C / (N : ℝ) ^ (1 + ε); rw [hfub]
  have hGi_int : Integrable G_i (skStdMeasure N) := integrable_of_cont_bd_sm hGi_cont hGi_bd
  have hGiS_int := integrable_of_cont_bd_sm (f := fun w ↦ G_i w * skSech4Mean t h (qOff w))
    (hGi_cont.mul ((continuous_skSech4Mean t h).comp hqOff_cont)) (M := 4) fun w ↦ by
      rw [abs_mul, abs_of_nonneg (skSech4Mean_nonneg t h _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (skSech4Mean_le_one t h _)).trans (hGi_bd w)
  have hqdiff_bd (w : SKBond N → ℝ) : |q_fp - qOff w| ≤ 1 := by
    have hm := skOverlapMeanOff_mem_Icc (skUnif t w) h {i}
    exact abs_le.mpr ⟨by linarith [hq_mem.1, hm.2], by linarith [hq_mem.2, hm.1]⟩
  have hterm_int (l : Fin N) := integrable_of_cont_bd_sm
    (f := fun w ↦ (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 * |q_fp - qOff w|)
    (((h2pt_cont l).pow 2).mul ((continuous_const.sub hqOff_cont).abs)) (M := 4) fun w ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (abs_nonneg _)]
      have h1 : (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 ≤ 4 := by
        nlinarith [abs_le.mp (abs_skTwoPt_le (skUnif t w) h ∅ {i} τ l j)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hqdiff_bd w)).trans h1
  have hGi_q_int := integrable_of_cont_bd_sm (f := fun w ↦ G_i w * |q_fp - qOff w|)
    (hGi_cont.mul ((continuous_const.sub hqOff_cont).abs)) (M := 4) fun w ↦ by
      rw [abs_mul, abs_of_nonneg (abs_nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hqdiff_bd w)).trans (hGi_bd w)
  have hdiff_le : |t * ∫ w, G_i w * skSech4Mean t h (qOff w) ∂skStdMeasure N -
        t * skSech4Mean t h q_fp * ∫ w, G_i w ∂skStdMeasure N| ≤
      (8 / (N : ℝ)) * ∑ l ∈ univ.erase i,
        ∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 * |q_fp - qOff w| ∂skStdMeasure N := by
    have hGi_c : Integrable (fun w ↦ G_i w * skSech4Mean t h q_fp) (skStdMeasure N) :=
      hGi_int.mul_const (skSech4Mean t h q_fp)
    have hsub_int : Integrable
        (fun w ↦ G_i w * (skSech4Mean t h (qOff w) - skSech4Mean t h q_fp)) (skStdMeasure N) :=
      (hGiS_int.sub hGi_c).congr (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)
    have hrw : t * ∫ w, G_i w * skSech4Mean t h (qOff w) ∂skStdMeasure N -
        t * skSech4Mean t h q_fp * ∫ w, G_i w ∂skStdMeasure N =
        t * ∫ w, G_i w * (skSech4Mean t h (qOff w) - skSech4Mean t h q_fp) ∂skStdMeasure N := by
      have hmul_c : skSech4Mean t h q_fp * ∫ w, G_i w ∂skStdMeasure N =
          ∫ w, G_i w * skSech4Mean t h q_fp ∂skStdMeasure N := by
        rw [mul_comm, ← integral_mul_const]
      rw [show t * ∫ w, G_i w * skSech4Mean t h (qOff w) ∂skStdMeasure N -
            t * skSech4Mean t h q_fp * ∫ w, G_i w ∂skStdMeasure N =
          t * ((∫ w, G_i w * skSech4Mean t h (qOff w) ∂skStdMeasure N) -
            ∫ w, G_i w * skSech4Mean t h q_fp ∂skStdMeasure N) by rw [← hmul_c]; ring,
        ← integral_sub hGiS_int hGi_c]
      congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hrw, abs_mul, abs_of_nonneg ht0]
    have hmono := integral_mono hsub_int.abs (hGi_q_int.const_mul 8) fun w ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg (hGi_nn w)]
      have hlip := abs_skSech4Mean_sub_le ht0 h
        (skOverlapMeanOff_mem_Icc (skUnif t w) h {i}).1 hq_mem.1
      rw [abs_sub_comm (qOff w) q_fp] at hlip
      have hlip8 : |skSech4Mean t h (qOff w) - skSech4Mean t h q_fp| ≤ 8 * |q_fp - qOff w| :=
        hlip.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      exact (mul_le_mul_of_nonneg_left hlip8 (hGi_nn w)).trans_eq (by ring)
    rw [integral_const_mul] at hmono
    have hexpand : 8 * ∫ w, G_i w * |q_fp - qOff w| ∂skStdMeasure N =
        (8 / (N : ℝ)) * ∑ l ∈ univ.erase i,
          ∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 * |q_fp - qOff w| ∂skStdMeasure N := by
      rw [show (fun w ↦ G_i w * |q_fp - qOff w|) = fun w ↦ (N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
            (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 * |q_fp - qOff w| from
          funext fun _ ↦ by dsimp [G_i]; rw [mul_assoc, Finset.sum_mul],
        integral_const_mul, integral_finsetSum _ fun l _ ↦ hterm_int l]; ring
    exact (mul_le_mul ht_lt1.le (abs_integral_le_integral_abs.trans hmono)
      (abs_nonneg _) zero_le_one).trans_eq (by rw [one_mul, hexpand])
  let off : Finset (Fin N) := (univ.erase i).erase j
  have hj_mem : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (univ.erase i) _ hj_mem, mul_add] at hdiff_le
  have hdiag_bd : (8 / (N : ℝ)) * ∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ j j) ^ 2 * |q_fp - qOff w|
      ∂skStdMeasure N ≤ 8 * √C_q / (N : ℝ) ^ (1 + ε) := by
    have hq_abs_int := integrable_of_cont_bd_sm (f := fun w ↦ |q_fp - qOff w|)
      (continuous_const.sub hqOff_cont).abs (M := 1) fun w ↦ by
        rw [abs_of_nonneg (abs_nonneg _)]; exact hqdiff_bd w
    have him := integral_mono (hterm_int j) hq_abs_int fun w ↦ by
      have hself := abs_le.mp (abs_skTwoPt_self_le_one (skUnif t w) h ∅ {i} τ j)
      exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith)
    have hcs := integral_abs_tapOverlap_sub_le ht0 ht_lt1 h i hC_q.le
      (hbd_q N h i (p := (2 : ℝ)) le_rfl)
    have hexp54 : (8 / (N : ℝ)) * (√C_q / (N : ℝ) ^ (1 / 4 : ℝ)) =
        8 * √C_q / (N : ℝ) ^ (5 / 4 : ℝ) := by
      rw [div_mul_div_comm]; congr 1
      nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hNpos]; norm_num
    exact ((mul_le_mul_of_nonneg_left (him.trans hcs) (by positivity)).trans_eq hexp54).trans
      (div_rpow_le_div_rpow_sm hN1 (by positivity) (by linarith))
  have hoff_term (l : Fin N) (hl : l ∈ off) :
      ∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 * |q_fp - qOff w| ∂skStdMeasure N ≤
        C_yh / (N : ℝ) ^ (1 + ε) := by
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    let a : (SKBond N → ℝ) → ℝ := fun w ↦ (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2
    let b : (SKBond N → ℝ) → ℝ := fun w ↦ |q_fp - qOff w|
    have hap_eq (w : SKBond N → ℝ) : a w ^ p = |skTwoPt (skUnif t w) h ∅ {i} τ l j| ^ (2 + δ₀) := by
      dsimp [a, p]; rw [← sq_abs, ← Real.rpow_two |skTwoPt (skUnif t w) h ∅ {i} τ l j|,
        ← Real.rpow_mul (abs_nonneg _)]; congr 1; ring
    have hap_int : Integrable (fun w ↦ a w ^ p) (skStdMeasure N) := by
      simp_rw [hap_eq]
      exact integrable_of_cont_bd_sm (((h2pt_cont l).abs).rpow_const fun _ ↦ Or.inr (by linarith))
        (M := (2 : ℝ) ^ (2 + δ₀)) fun w ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (abs_skTwoPt_le (skUnif t w) h ∅ {i} τ l j)
            (by linarith)
    have hbq_int := integrable_of_cont_bd_sm (f := fun w ↦ b w ^ q')
      (((continuous_const.sub hqOff_cont).abs).rpow_const fun _ ↦ Or.inr (by linarith)) (M := 1)
      fun w ↦ by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
                 exact Real.rpow_le_one (abs_nonneg _) (hqdiff_bd w) (by linarith)
    have hIa : ∫ w, a w ^ p ∂skStdMeasure N ≤ C_m / (N : ℝ) ^ (1 + δ₀ / 2) := by
      simp_rw [hap_eq]; exact h_m N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ {i} hlj τ
    have hy := integral_mul_le_rpow_of_young_sm (fun _ ↦ sq_nonneg _) (fun _ ↦ abs_nonneg _)
      hpq' (hterm_int l) hap_int hbq_int (by positivity) (by positivity) hIa (hbd_q N h i hq'_ge2)
    have hAp : (C_m / (N : ℝ) ^ (1 + δ₀ / 2)) ^ (1 / p) = C_m ^ (1 / p) / (N : ℝ) := by
      rw [Real.div_rpow hC_m.le (by positivity), ← Real.rpow_mul hNpos.le,
        show (1 + δ₀ / 2) * (1 / p) = 1 by dsimp [p]; field_simp [hp2_ne], Real.rpow_one]
    have hBq : (C_q / (N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / q') = C_q ^ (1 / q') / (N : ℝ) ^ η₀ := by
      rw [Real.div_rpow hC_q.le (by positivity), ← Real.rpow_mul hNpos.le,
        show (1 / 2 : ℝ) * (1 / q') = η₀ by dsimp [q', η₀]; field_simp [hδ₀_pos.ne', hp2_ne]]
    have hprod_yh : (C_m / (N : ℝ) ^ (1 + δ₀ / 2)) ^ (1 / p) *
        (C_q / (N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / q') = C_yh / (N : ℝ) ^ (1 + η₀) := by
      rw [hAp, hBq, div_mul_div_comm]; congr 1
      nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hNpos]
    exact (hy.trans_eq hprod_yh).trans (div_rpow_le_div_rpow_sm hN1 hCyh_pos.le (by linarith))
  have hoff_bd : (8 / (N : ℝ)) * ∑ l ∈ off,
      ∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 * |q_fp - qOff w| ∂skStdMeasure N ≤
      8 * C_yh / (N : ℝ) ^ (1 + ε) := by
    have hoff_card : (off.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ off).trans_eq (Fintype.card_fin N)
    have hsum : ∑ l ∈ off, ∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 * |q_fp - qOff w|
          ∂skStdMeasure N ≤ (N : ℝ) * (C_yh / (N : ℝ) ^ (1 + ε)) :=
      (Finset.sum_le_sum (g := fun _ ↦ C_yh / (N : ℝ) ^ (1 + ε)) hoff_term).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hoff_card (by positivity))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hNpos.ne'])
  exact hdiff_le.trans ((add_le_add hdiag_bd hoff_bd).trans_eq (by dsimp [C]; ring))

private lemma abs_integral_cavity_twoPt_avg_sub_le
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        let S4 := skSech4Mean t h (skTapOverlap t h)
        |(t * S4 * ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
            (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2) ∂skStdMeasure N) -
          ((t / (N : ℝ)) * S4 ^ 2 +
            t * S4 * ∫ w, (skTwoPt (skUnif t w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N)| ≤
          C / (N : ℝ) ^ (1 + ε) := by
  have ht_le1 : t ≤ 1 := (ht1.trans log_two_lt_one_sm).le
  obtain ⟨C_mrem, hC_mrem, hbd_mrem⟩ := skMag_sub_removed_sq_integral_le ht0 ht1
  obtain ⟨C_sech, hC_sech, hbd_sech⟩ := one_sub_skMag_sq_sq_integral_sub_skSech4Mean_le ht0 ht1
  obtain ⟨ε_rem, hε_rem, hbd_rem⟩ := skTwoPt_sub_removed_sq_integral_le ht0 ht1
  obtain ⟨C_2pt, hC_2pt, hbd_2pt⟩ := skTwoPt_sq_integral_le ht0 ht1
  refine ⟨min (ε_rem / 4) (1 / 4), lt_min (by positivity) (by norm_num), fun ε hε ↦ ?_⟩
  have h4ε : 4 * ε ∈ Set.Ioo (0 : ℝ) ε_rem :=
    ⟨by linarith [hε.1], by have := hε.2.trans_le (min_le_left _ _); linarith⟩
  have hε_4 : ε ≤ 1 / 4 := hε.2.le.trans (min_le_right _ _)
  obtain ⟨C_rem, hC_rem, h_rem⟩ := hbd_rem (4 * ε) h4ε
  let C : ℝ := (4 * √C_mrem + C_sech) + (2 * √(C_rem * C_2pt) + 2 * C_2pt)
  refine ⟨C, by dsimp [C]; positivity, fun N h τ i j hij ↦ ?_⟩; intro S4
  have hN2 : 2 ≤ N := two_le_of_ne_sm hij
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by positivity
  have hS4_mem := skSech4Mean_mem_Icc t h (skTapOverlap t h)
  have htS4_nn : 0 ≤ t * S4 := mul_nonneg ht0 hS4_mem.1
  have htS4_le1 : t * S4 ≤ 1 := (mul_le_of_le_one_right ht0 hS4_mem.2).trans ht_le1
  let s : SKBond N → ℝ := fun _ ↦ t; let off : Finset (Fin N) := (univ.erase i).erase j
  have hj_mem : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hterm_int (l : Fin N) := integrable_comp_skScaledMatrix_of_polyDerivBounded s
    (polyDerivBounded_skTwoPt h ∅ {i} τ l j).sq
  let I_jj : ℝ := ∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ j j) ^ 2 ∂skStdMeasure N
  let I_off : ℝ := ∑ l ∈ off, ∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 ∂skStdMeasure N
  let E2 : ℝ := ∫ w, (skTwoPt (skUnif t w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N
  have havg_split : ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
        (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2) ∂skStdMeasure N =
      (N : ℝ)⁻¹ * I_jj + (N : ℝ)⁻¹ * I_off := by
    rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ hterm_int l,
      ← Finset.add_sum_erase (univ.erase i) _ hj_mem, mul_add]
  have hdiag_diff : |t * S4 * ((N : ℝ)⁻¹ * I_jj) - (t / (N : ℝ)) * S4 ^ 2| ≤
      (4 * √C_mrem + C_sech) / (N : ℝ) ^ (1 + ε) := by
    let mj : (SKBond N → ℝ) → ℝ := fun w ↦ skMag (skUnif t w) h ∅ ∅ τ j
    let mji : (SKBond N → ℝ) → ℝ := fun w ↦ skMag (skUnif t w) h ∅ {i} τ j
    have hmj_cont :=
      (contDiff_skMag (n := 0) h ∅ ∅ τ j).continuous.comp (continuous_skScaledMatrix s)
    have hmji_cont :=
      (contDiff_skMag (n := 0) h ∅ {i} τ j).continuous.comp (continuous_skScaledMatrix s)
    have hself_eq : I_jj = ∫ w, (1 - (mji w) ^ 2) ^ 2 ∂skStdMeasure N :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [mji]; rw [skTwoPt_self])
    have hmrem_bd : ∫ w, (mji w - mj w) ^ 2 ∂skStdMeasure N ≤ C_mrem / (N : ℝ) := by
      have hr := hbd_mrem N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ (notMem_empty i) hij.symm (notMem_empty j) τ
      simp only [insert_empty_eq] at hr
      exact (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [mji, mj]; ring)).le.trans hr
    have hrem_diff := abs_integral_one_sub_sq_sq_sub_le hN1 hmji_cont hmj_cont
      (fun w ↦ abs_skMag_le_one (skUnif t w) h ∅ {i} τ j)
      (fun w ↦ abs_skMag_le_one (skUnif t w) h ∅ ∅ τ j) hC_mrem.le hmrem_bd
    have htot_j : |I_jj - S4| ≤ (4 * √C_mrem + C_sech) / (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hself_eq]; exact (abs_sub_le _ (∫ w, (1 - (mj w) ^ 2) ^ 2 ∂skStdMeasure N) _).trans
        ((add_le_add hrem_diff (hbd_sech N h τ j)).trans_eq (by ring))
    have hexp54 : (1 / (N : ℝ)) * ((4 * √C_mrem + C_sech) / (N : ℝ) ^ (1 / 4 : ℝ)) =
        (4 * √C_mrem + C_sech) / (N : ℝ) ^ (5 / 4 : ℝ) := by
      rw [div_mul_div_comm, one_mul]; congr 1
      nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hNpos]; norm_num
    rw [show t * S4 * ((N : ℝ)⁻¹ * I_jj) - (t / (N : ℝ)) * S4 ^ 2 =
          (t * S4 / (N : ℝ)) * (I_jj - S4) by ring,
      abs_mul, abs_of_nonneg (div_nonneg htS4_nn hNpos.le)]
    exact ((mul_le_mul (div_le_div_of_nonneg_right htS4_le1 hNpos.le) htot_j
      (abs_nonneg _) (by positivity)).trans_eq hexp54).trans
      (div_rpow_le_div_rpow_sm hN1 (by positivity) (by linarith))
  have hoff_diff : |t * S4 * ((N : ℝ)⁻¹ * I_off) - t * S4 * E2| ≤
      (2 * √(C_rem * C_2pt) + 2 * C_2pt) / (N : ℝ) ^ (1 + ε) := by
    have hl_diff (l : Fin N) (hl : l ∈ off) :
        |(∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 ∂skStdMeasure N) - E2| ≤
          2 * √(C_rem * C_2pt) / (N : ℝ) ^ (1 + ε) := by
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
      dsimp only [E2]; rw [← skTwoPt_sq_integral_perm_eq t h τ hlj hij]
      have hIdiff : ∫ w, (skTwoPt (skScaledMatrix s w) h ∅ {i} τ l j -
            skTwoPt (skScaledMatrix s w) h ∅ ∅ τ l j) ^ 2 ∂skStdMeasure N ≤
          C_rem / (N : ℝ) ^ (1 + 2 * ε) := by
        have hr := h_rem N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ hli.symm hij hlj
          (notMem_empty i) (notMem_empty l) (notMem_empty j) τ
        simp only [insert_empty_eq, show 1 + 4 * ε / 2 = 1 + 2 * ε by ring] at hr
        exact (integral_congr_ae (ae_of_all _ fun _ ↦ by ring)).le.trans hr
      have hcs := abs_integral_sq_sub_sq_poly_le_sm hNpos
        (polyDerivBounded_skTwoPt h ∅ {i} τ l j) (polyDerivBounded_skTwoPt h ∅ ∅ τ l j)
        hC_rem hC_2pt hC_2pt hIdiff
        (hbd_2pt N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ {i} hlj τ)
        (hbd_2pt N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ ∅ hlj τ)
      exact hcs.trans_eq (by
        rw [show 2 * C_rem * (C_2pt + C_2pt) = 2 ^ 2 * (C_rem * C_2pt) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two])
    have hE2_nn : 0 ≤ E2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hE2_bd : E2 ≤ C_2pt / (N : ℝ) := hbd_2pt N h (fun _ ↦ ⟨ht0, le_rfl⟩) ∅ ∅ hij τ
    have hoff_card_nat : off.card = N - 2 := by
      dsimp [off]; rw [Finset.card_erase_of_mem hj_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    have hoff_card_real : (off.card : ℝ) = (N : ℝ) - 2 := by
      rw [hoff_card_nat, Nat.cast_sub hN2]; norm_num
    have hoff_card_le : (off.card : ℝ) ≤ (N : ℝ) := by linarith
    have hsum_diff : |(N : ℝ)⁻¹ * I_off - (N : ℝ)⁻¹ * ((off.card : ℝ) * E2)| ≤
        2 * √(C_rem * C_2pt) / (N : ℝ) ^ (1 + ε) := by
      dsimp only [I_off]
      rw [show (off.card : ℝ) * E2 = ∑ _ ∈ off, E2 by simp, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
      have habs_sum : |∑ l ∈ off,
            ((∫ w, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2 ∂skStdMeasure N) - E2)| ≤
          (N : ℝ) * (2 * √(C_rem * C_2pt) / (N : ℝ) ^ (1 + ε)) :=
        ((Finset.abs_sum_le_sum_abs _ off).trans
          (Finset.sum_le_sum (g := fun _ ↦ 2 * √(C_rem * C_2pt) / (N : ℝ) ^ (1 + ε)) hl_diff)).trans
          (by rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hoff_card_le (by positivity))
      exact (mul_le_mul_of_nonneg_left habs_sum (inv_nonneg.mpr hNpos.le)).trans_eq
        (by field_simp [hNpos.ne'])
    have hcard_err : |(N : ℝ)⁻¹ * ((off.card : ℝ) * E2) - E2| ≤ 2 * C_2pt / (N : ℝ) ^ (1 + ε) := by
      rw [show (N : ℝ)⁻¹ * ((off.card : ℝ) * E2) - E2 = -(2 / (N : ℝ) * E2) by
            rw [hoff_card_real]; field_simp [hNpos.ne']; ring,
        abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hE2_nn)]
      have h2N : (2 / (N : ℝ)) * E2 ≤ 2 * C_2pt / (N : ℝ) ^ (2 : ℝ) :=
        (mul_le_mul_of_nonneg_left hE2_bd (by positivity)).trans_eq (by rw [Real.rpow_two]; ring)
      exact h2N.trans (div_rpow_le_div_rpow_sm hN1 (by positivity) (by linarith))
    have hcomb_avg : |(N : ℝ)⁻¹ * I_off - E2| ≤
        (2 * √(C_rem * C_2pt) + 2 * C_2pt) / (N : ℝ) ^ (1 + ε) :=
      (abs_sub_le _ ((N : ℝ)⁻¹ * ((off.card : ℝ) * E2)) _).trans
        ((add_le_add hsum_diff hcard_err).trans_eq (by ring))
    rw [← mul_sub, abs_mul, abs_of_nonneg htS4_nn]
    exact (mul_le_of_le_one_left (abs_nonneg _) htS4_le1).trans hcomb_avg
  change |(t * S4 * ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
        (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2) ∂skStdMeasure N) -
      ((t / (N : ℝ)) * S4 ^ 2 + t * S4 * E2)| ≤ C / (N : ℝ) ^ (1 + ε)
  rw [havg_split, show t * S4 * ((N : ℝ)⁻¹ * I_jj + (N : ℝ)⁻¹ * I_off) -
      ((t / (N : ℝ)) * S4 ^ 2 + t * S4 * E2) =
    (t * S4 * ((N : ℝ)⁻¹ * I_jj) - (t / (N : ℝ)) * S4 ^ 2) +
      (t * S4 * ((N : ℝ)⁻¹ * I_off) - t * S4 * E2) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hdiag_diff hoff_diff).trans_eq (by dsimp [C]; ring))

end OverlapConcentrationAndCavityReplacement

section MainAsymptotic

/-- Leading-order asymptotic second moment of off-diagonal two-point correlation functions (`i ≠ j`)
for $0 \le t < \log 2$: for all sufficiently small $\varepsilon > 0$, there exists $C > 0$
independent of $N, h, \tau, i, j$ such that
$$\Bigl|\mathbb{E}[m_{ij}^2] - \frac{t}{N}\bigl(1 - t\,\mathbb{E}_Z[\cosh^{-4}(h + \sqrt{t q}\, Z)]
  \bigr)^{-1}\bigl(\mathbb{E}_Z[\cosh^{-4}(h + \sqrt{t q}\, Z)]\bigr)^2\Bigr|
  \le \frac{C}{N^{1 + \varepsilon}},$$
where `q = skTapOverlap t h`. -/
theorem exists_eps_forall_skTwoPt_sq_integral_asymptotic
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
        |(∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N) -
          (t / (N : ℝ)) * (1 - t * skSech4Mean t h (skTapOverlap t h))⁻¹ *
            skSech4Mean t h (skTapOverlap t h) ^ 2| ≤ C / (N : ℝ) ^ (1 + ε) := by
  have ht_lt1 : t < 1 := ht1.trans log_two_lt_one_sm
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
  obtain ⟨ε₁, hε₁, hbd₁⟩ := abs_integral_skTwoPt_sq_sub_sech4_cavity_le ht0 ht1
  obtain ⟨ε₂, hε₂, hbd₂⟩ := abs_integral_sech4_cavity_sub_skSech4Mean_mul_le ht0 ht1
  obtain ⟨ε₃, hε₃, hbd₃⟩ := abs_integral_cavity_twoPt_avg_sub_le ht0 ht1
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hbd₁ ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨C₂, hC₂, h₂⟩ := hbd₂ ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨C₃, hC₃, h₃⟩ := hbd₃ ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  let C₆ : ℝ := C₁ + C₂ + C₃; let C : ℝ := (1 - t)⁻¹ * C₆
  refine ⟨C, by dsimp [C, C₆]; positivity, fun N h τ i j hij ↦ ?_⟩
  let E2 : ℝ := ∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N
  let S4 : ℝ := skSech4Mean t h (skTapOverlap t h); let D : ℝ := 1 - t * S4
  have hD_pos : 0 < D := one_sub_mul_skSech4Mean_pos ht0 ht_lt1 h (skTapOverlap t h)
  have h1mt_le_D : 1 - t ≤ D := by
    have hle : t * S4 ≤ t := mul_le_of_le_one_right ht0 (skSech4Mean_le_one t h _)
    dsimp [D]; linarith
  have hD_inv_le : D⁻¹ ≤ (1 - t)⁻¹ := inv_anti₀ h1mt_pos h1mt_le_D
  let T₁ : ℝ := ∫ w, t * sech4Fn (skCavField h τ i (skUnif t w)) *
    ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i, (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2) ∂skStdMeasure N
  let T₂ : ℝ := t * S4 * ∫ w, ((N : ℝ)⁻¹ * ∑ l ∈ univ.erase i,
    (skTwoPt (skUnif t w) h ∅ {i} τ l j) ^ 2) ∂skStdMeasure N
  let T₃ : ℝ := (t / (N : ℝ)) * S4 ^ 2 + t * S4 * E2
  have htheta6 : |D * E2 - (t / (N : ℝ)) * S4 ^ 2| ≤ C₆ / (N : ℝ) ^ (1 + ε) := by
    rw [show D * E2 - (t / (N : ℝ)) * S4 ^ 2 = (E2 - T₁) + (T₁ - T₂) + (T₂ - T₃) by
      dsimp [D, T₃]; ring]
    have htri := (abs_add_le (E2 - T₁ + (T₁ - T₂)) (T₂ - T₃)).trans
      (add_le_add (abs_add_le (E2 - T₁) (T₁ - T₂)) le_rfl)
    exact htri.trans ((add_le_add (add_le_add (h₁ N h τ hij) (h₂ N h τ hij))
      (h₃ N h τ hij)).trans_eq (by dsimp [C₆]; ring))
  have hdiv : E2 - (t / (N : ℝ)) * D⁻¹ * S4 ^ 2 = D⁻¹ * (D * E2 - (t / (N : ℝ)) * S4 ^ 2) := by
    field_simp [hD_pos.ne']
  change |E2 - (t / (N : ℝ)) * D⁻¹ * S4 ^ 2| ≤ C / (N : ℝ) ^ (1 + ε)
  rw [hdiv, abs_mul, abs_of_nonneg (inv_pos.mpr hD_pos).le]
  exact (mul_le_mul hD_inv_le htheta6 (abs_nonneg _) (inv_pos.mpr h1mt_pos).le).trans_eq
    (by dsimp [C]; ring)

/-- Fixed-point equation form of the off-diagonal two-point second moment asymptotic: for any
solution `q` of $q = \mathbb{E}_Z[\tanh^2(h + \sqrt{t q}\, Z)]$ at $0 \le t < \log 2$ and all
$i \neq j$, $\mathbb{E}[m_{ij}^2]$ agrees with
$(t / N) (1 - t\, \mathrm{skSech4Mean}\, t\, h\, q)^{-1} (\mathrm{skSech4Mean}\, t\, h\, q)^2$ up
to $O(N^{-(1 + \varepsilon)})$. -/
theorem exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (h : ℝ) (τ : Fin N → Bool) {q : ℝ},
        q = ∫ z, Real.tanh (h + √(t * q) * z) ^ 2 ∂gaussianReal 0 1 →
        ∀ {i j : Fin N}, i ≠ j →
          |(∫ w, (skTwoPt (skScaledMatrix (fun _ ↦ t) w) h ∅ ∅ τ i j) ^ 2 ∂skStdMeasure N) -
            (t / (N : ℝ)) * (1 - t * skSech4Mean t h q)⁻¹ *
              skSech4Mean t h q ^ 2| ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_sq_integral_asymptotic ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩; obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun N h τ {q} hq {i j} hij ↦ ?_⟩
  rw [skTapOverlap_eq ht0 (ht1.trans log_two_lt_one_sm) ((skTapOverlapFn_def t h q).trans hq.symm)]
  exact hbdC N h τ hij

/-- Arbitrary-probability-space transfer of `exists_eps_forall_skTwoPt_sq_integral_asymptotic` for
any symmetric zero-diagonal coupling matrix `g` with independent $\mathcal{N}(0, t / N)$
off-diagonal bonds. -/
theorem exists_eps_forall_skTwoPt_sq_integral_asymptotic_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) → (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N, HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
          (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ) (τ : Fin N → Bool) {i j : Fin N}, i ≠ j →
          |(∫ ω, (skTwoPt (g ω) h ∅ ∅ τ i j) ^ 2 ∂P) -
            (t / (N : ℝ)) * (1 - t * skSech4Mean t h (skTapOverlap t h))⁻¹ *
              skSech4Mean t h (skTapOverlap t h) ^ 2| ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_sq_integral_asymptotic ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩; obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h τ {i j} hij ↦ ?_⟩
  have hcont : Continuous (fun M : Fin N → Fin N → ℝ ↦ (skTwoPt M h ∅ ∅ τ i j) ^ 2) :=
    (contDiff_skTwoPt (n := 0) h ∅ ∅ τ i j).continuous.pow 2
  rw [integral_sk_eq_std_of_continuous ht0 hsym hdiag hindep hlaw hcont]
  exact hbdC N h τ hij

/-- Arbitrary-probability-space transfer of
`exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt` for any solution `q` of
$q = \mathbb{E}_Z[\tanh^2(h + \sqrt{t q}\, Z)]$. -/
theorem exists_eps_forall_skTwoPt_sq_integral_asymptotic_fixedPt_of_hasLaw.{u}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < Real.log 2) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∃ C > (0 : ℝ),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {g : Ω → Fin N → Fin N → ℝ},
        (∀ ω a b, g ω b a = g ω a b) → (∀ ω a, g ω a a = 0) →
        iIndepFun (fun (e : SKBond N) ω ↦ g ω e.1.1 e.1.2) P →
        (∀ e : SKBond N, HasLaw (fun ω ↦ g ω e.1.1 e.1.2)
          (gaussianReal 0 ⟨t / N, div_nonneg ht0 (Nat.cast_nonneg N)⟩) P) →
        ∀ (h : ℝ) (τ : Fin N → Bool) {q : ℝ},
          q = ∫ z, Real.tanh (h + √(t * q) * z) ^ 2 ∂gaussianReal 0 1 →
          ∀ {i j : Fin N}, i ≠ j →
            |(∫ ω, (skTwoPt (g ω) h ∅ ∅ τ i j) ^ 2 ∂P) -
              (t / (N : ℝ)) * (1 - t * skSech4Mean t h q)⁻¹ *
                skSech4Mean t h q ^ 2| ≤ C / (N : ℝ) ^ (1 + ε) := by
  obtain ⟨ε₀, hε₀, hbd⟩ := exists_eps_forall_skTwoPt_sq_integral_asymptotic_of_hasLaw.{u} ht0 ht1
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩; obtain ⟨C, hC, hbdC⟩ := hbd ε hε
  refine ⟨C, hC, fun {Ω} _ {P N g} hsym hdiag hindep hlaw h τ {q} hq {i j} hij ↦ ?_⟩
  rw [skTapOverlap_eq ht0 (ht1.trans log_two_lt_one_sm) ((skTapOverlapFn_def t h q).trans hq.symm)]
  exact hbdC hsym hdiag hindep hlaw h τ hij

end MainAsymptotic

end Papers.arxiv_2102_10178
