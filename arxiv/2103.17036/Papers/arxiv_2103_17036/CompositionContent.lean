module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17036.Defs
public import Papers.arxiv_2103_17036.Equivalence
public import Papers.arxiv_2103_17036.CompositionMinors

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Composition Content and Degenerate Counterexamples (`arXiv:2103.17036v1`, Section 1.6)

This module formalizes Gauss's Conclusion 4 on the content of a composite binary quadratic form
(`content_dvd_mul_of_isTransformableWith`, `content_eq_mul_of_isCompositeOf`), together with
degenerate counterexamples demonstrating the sharpness of the nonzero-determinant hypotheses in
Conclusions 1–3 (`not_conclusion1_of_det_zero`, `not_conclusion2_of_det_zero`,
`not_conclusion3_of_det_zero`).

## Source correspondence & notes

* `main.tex` (`arXiv:2103.17036v1`), lines 916–924.
* Notes: Conclusions 1 and 3 fail when `gaussDet F = 0` (`not_conclusion1_of_det_zero`,
  `not_conclusion3_of_det_zero`), and Conclusion 2's determinant bound fails when
  `d₁ m₂² = d₂ m₁² = 0` (`not_conclusion2_of_det_zero`).
-/

public section

namespace Papers.arxiv_2103_17036

open TauCeti TauCeti.BinaryQuadraticForm

/-! ### Conclusion 4: content of composite forms (`main.tex:921`) -/

/-- Gauss's Conclusion 4a (`main.tex:921`): `F.content ∣ f₁.content * f₂.content` always. -/
theorem content_dvd_mul_of_isTransformableWith {F f₁ f₂ : BinaryQuadraticForm ℤ}
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) :
    F.content ∣ f₁.content * f₂.content := by
  have h1 : ∀ x₁ y₁ : ℤ, (F.content : ℤ) ∣ ((f₂.content : ℤ) • f₁).eval x₁ y₁ := fun x₁ y₁ ↦ by
    have h2 : F.content ∣ (f₁.eval x₁ y₁ • f₂).content :=
      (dvd_content_iff_forall_eval _ _).mpr fun x₂ y₂ ↦ by
        rw [eval_smul', ← isTransformableWith_iff.mp htrans x₁ y₁ x₂ y₂]
        exact (F.dvd_content_iff_forall_eval F.content).mp dvd_rfl _ _
    rw [content_smul'] at h2; rw [eval_smul']
    exact Int.natCast_dvd.mpr (by simpa [Int.natAbs_mul, mul_comm] using h2)
  simpa [content_smul', Int.natAbs_natCast, mul_comm] using
    ((dvd_content_iff_forall_eval ((f₂.content : ℤ) • f₁) F.content).mpr h1)

private theorem minor_sq_mul_content_dvd {F f₁ f₂ : BinaryQuadraticForm ℤ}
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
    (h14 : (f₁.content * f₂.content : ℤ) ∣ F.polarForm ![p₁, q₁] ![p₄, q₄])
    (h23 : (f₁.content * f₂.content : ℤ) ∣ F.polarForm ![p₂, q₂] ![p₃, q₃]) :
    ∀ Δ ∈ [compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄, compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄,
        compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄, compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄,
        compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄, compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄],
      (f₁.content * f₂.content : ℤ) ∣ Δ ^ 2 * (F.content : ℤ) := by
  have hev : ∀ x₁ y₁ x₂ y₂ : ℤ, (f₁.content * f₂.content : ℤ) ∣
      F.eval (p₁ * x₁ * x₂ + p₂ * x₁ * y₂ + p₃ * y₁ * x₂ + p₄ * y₁ * y₂)
        (q₁ * x₁ * x₂ + q₂ * x₁ * y₂ + q₃ * y₁ * x₂ + q₄ * y₁ * y₂) := fun x₁ y₁ x₂ y₂ ↦ by
    rw [isTransformableWith_iff.mp htrans]
    exact mul_dvd_mul ((f₁.dvd_content_iff_forall_eval _).mp dvd_rfl _ _)
      ((f₂.dvd_content_iff_forall_eval _).mp dvd_rfl _ _)
  have hv₁ : (f₁.content * f₂.content : ℤ) ∣ F.eval p₁ q₁ := by simpa using hev 1 0 1 0
  have hv₂ : (f₁.content * f₂.content : ℤ) ∣ F.eval p₂ q₂ := by simpa using hev 1 0 0 1
  have hv₃ : (f₁.content * f₂.content : ℤ) ∣ F.eval p₃ q₃ := by simpa using hev 0 1 1 0
  have hv₄ : (f₁.content * f₂.content : ℤ) ∣ F.eval p₄ q₄ := by simpa using hev 0 1 0 1
  have hpol : ∀ {u₁ v₁ u₂ v₂ : ℤ},
      (f₁.content * f₂.content : ℤ) ∣ F.eval (u₁ + u₂) (v₁ + v₂) →
      (f₁.content * f₂.content : ℤ) ∣ F.eval u₁ v₁ →
      (f₁.content * f₂.content : ℤ) ∣ F.eval u₂ v₂ →
      (f₁.content * f₂.content : ℤ) ∣ F.polarForm ![u₁, v₁] ![u₂, v₂] := by
    intro u₁ v₁ u₂ v₂ hs h1 h2
    have he := F.eval_add_vec ![u₁, v₁] ![u₂, v₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he
    rw [show F.polarForm ![u₁, v₁] ![u₂, v₂] =
        F.eval (u₁ + u₂) (v₁ + v₂) - F.eval u₁ v₁ - F.eval u₂ v₂ by linarith]
    exact dvd_sub (dvd_sub hs h1) h2
  have hpair : ∀ {u₁ v₁ u₂ v₂ : ℤ}, (f₁.content * f₂.content : ℤ) ∣ F.eval u₁ v₁ →
      (f₁.content * f₂.content : ℤ) ∣ F.eval u₂ v₂ →
      (f₁.content * f₂.content : ℤ) ∣ F.polarForm ![u₁, v₁] ![u₂, v₂] →
      (f₁.content * f₂.content : ℤ) ∣ (u₁ * v₂ - v₁ * u₂) ^ 2 * (F.content : ℤ) := by
    intro u₁ v₁ u₂ v₂ hfu₁ hfu₂ hpol_
    let G := substForm !![u₁, u₂; v₁, v₂] F
    have hGb : G.b = F.polarForm ![u₁, v₁] ![u₂, v₂] := by
      simp only [G, substForm_b, polarForm_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hGc : f₁.content * f₂.content ∣ G.content := (G.dvd_content_iff _).mpr
      ⟨by simpa [G, substForm_a, eval_def] using hfu₁, by rw [hGb]; exact_mod_cast hpol_,
        by simpa [G, substForm_c, eval_def] using hfu₂⟩
    have hscale : substForm !![v₂, -u₂; -v₁, u₁] G = ((u₁ * v₂ - v₁ * u₂) ^ 2) • F := by
      ext <;> simp [G, substForm_a, substForm_b, substForm_c] <;> ring
    have hFdvd : f₁.content * f₂.content ∣ (((u₁ * v₂ - v₁ * u₂) ^ 2) • F).content :=
      (dvd_content_iff_forall_eval _ _).mpr fun x y ↦ by
        rw [← hscale, substForm_eval]; exact (G.dvd_content_iff_forall_eval _).mp hGc _ _
    rw [content_smul', Int.natAbs_pow] at hFdvd
    simpa [Nat.cast_mul, Nat.cast_pow] using Int.natCast_dvd_natCast.mpr hFdvd
  intro Δ hΔ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [compP_def] using hpair hv₁ hv₂ (hpol (by simpa using hev 1 0 1 1) hv₁ hv₂)
  · simpa [compQ_def] using hpair hv₁ hv₃ (hpol (by simpa using hev 1 1 1 0) hv₁ hv₃)
  · simpa [compR_def] using hpair hv₁ hv₄ h14
  · simpa [compS_def] using hpair hv₂ hv₃ h23
  · simpa [compT_def] using hpair hv₂ hv₄ (hpol (by simpa using hev 1 1 0 1) hv₂ hv₄)
  · simpa [compU_def] using hpair hv₃ hv₄ (hpol (by simpa using hev 0 1 1 1) hv₃ hv₄)

private theorem gcd_sq_mul (a b : ℤ) (M : ℕ) :
    Int.gcd (a ^ 2 * (M : ℤ)) (b ^ 2 * (M : ℤ)) = (Int.gcd a b) ^ 2 * M := by
  rw [Int.gcd_mul_right, Int.natAbs_natCast, int_gcd_sq]

private theorem gcd_sq_mul_nat (a : ℤ) (b M : ℕ) :
    Int.gcd (a ^ 2 * (M : ℤ)) (↑(b ^ 2 * M) : ℤ) = (Int.gcd a (b : ℤ)) ^ 2 * M := by
  simpa [Nat.cast_mul, Nat.cast_pow] using gcd_sq_mul a (b : ℤ) M

private theorem gaussForm_sq_of_det_zero {F : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hF0 : F ≠ 0) (hD : gaussDet F = 0) :
    ∃ w u₁ u₂ : ℤ, w ≠ 0 ∧ (u₁ ≠ 0 ∨ u₂ ≠ 0) ∧
      ∀ X Y : ℤ, w * F.eval X Y = (u₁ * X + u₂ * Y) ^ 2 := by
  obtain ⟨B, hB⟩ := isGaussForm_iff.mp hfF
  have hgb : gaussB F = B := by simp [gaussB_def, hB]
  have hBac : B ^ 2 = F.a * F.c := by rw [gaussDet_def, hgb] at hD; linear_combination hD
  by_cases ha : F.a ≠ 0
  · refine ⟨F.a, F.a, B, ha, Or.inl ha, fun X Y ↦ ?_⟩
    rw [eval_def, hB]; linear_combination -Y ^ 2 * hBac
  · push Not at ha
    have hB0 : B = 0 := by rw [ha, zero_mul] at hBac; exact sq_eq_zero_iff.mp hBac
    have hc : F.c ≠ 0 := fun hc0 ↦ hF0 (by ext <;> simp [ha, hB, hB0, hc0])
    refine ⟨F.c, 0, F.c, hc, Or.inr hc, fun X Y ↦ ?_⟩
    simp [eval_def, ha, hB, hB0]; ring

private theorem eq_zero_of_isComposite_zero_factor {F f₁ f₂ : BinaryQuadraticForm ℤ}
    (hfF : IsGaussForm F) (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂)
    {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (htrans : IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
    (hgcd1 : compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 1) (hzero : f₁ = 0 ∨ f₂ = 0) : F = 0 := by
  by_contra hF0
  have hmin0 : compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧ compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
      compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧ compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
      compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧ compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 := by
    by_cases hD : gaussDet F ≠ 0
    · have hL : compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
          compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
          compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 := by
        obtain ⟨-, h⟩ := quad_sq_prop (d := 0) (a := 0) (b := 0) (c := 0) hD
          fun x y ↦ by
            have hsq := comp_det_sq_left hfF hf₂ htrans x y
            rcases hzero with rfl | rfl
            · simpa [eval_zero] using hsq
            · simpa [gaussDet_def, gaussB_def] using hsq
        exact ⟨sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.1)),
          sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.2.2.2.1)),
          sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.2.2.2.2.2))⟩
      have hR : compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
          compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 ∧
          compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 0 := by
        obtain ⟨-, h⟩ := quad_sq_prop (d := 0) (a := 0) (b := 0) (c := 0) hD
          fun x y ↦ by
            have hsq := comp_det_sq_right hfF hf₁ htrans x y
            rcases hzero with rfl | rfl
            · simpa [gaussDet_def, gaussB_def] using hsq
            · simpa [eval_zero] using hsq
        exact ⟨sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.1)),
          sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.2.2.2.1)),
          sq_eq_zero_iff.mp (mul_left_cancel₀ hD (by simpa using h.2.2.2.2.2))⟩
      exact ⟨hL.1, hR.1, by omega, by omega, hR.2.2, hL.2.2⟩
    · push Not at hD
      obtain ⟨w, u₁, u₂, _, hu, hsq⟩ := gaussForm_sq_of_det_zero hfF hF0 hD
      have hev := isTransformableWith_iff.mp htrans
      have h0 : ∀ x₁ y₁ x₂ y₂ : ℤ,
          F.eval (p₁ * x₁ * x₂ + p₂ * x₁ * y₂ + p₃ * y₁ * x₂ + p₄ * y₁ * y₂)
            (q₁ * x₁ * x₂ + q₂ * x₁ * y₂ + q₃ * y₁ * x₂ + q₄ * y₁ * y₂) = 0 :=
        fun x₁ y₁ x₂ y₂ ↦ by rw [hev]; rcases hzero with rfl | rfl <;> simp [eval_zero]
      have hl : ∀ p q : ℤ, F.eval p q = 0 → u₁ * p + u₂ * q = 0 := fun p q hpq ↦
        sq_eq_zero_iff.mp (by simpa [hpq] using (hsq p q).symm)
      have hl1 := hl p₁ q₁ (by simpa using h0 1 0 1 0)
      have hl2 := hl p₂ q₂ (by simpa using h0 1 0 0 1)
      have hl3 := hl p₃ q₃ (by simpa using h0 0 1 1 0)
      have hl4 := hl p₄ q₄ (by simpa using h0 0 1 0 1)
      have hdet0 : ∀ {a b c d : ℤ}, u₁ * a + u₂ * b = 0 → u₁ * c + u₂ * d = 0 →
          a * d - b * c = 0 := fun {a b c d} h1 h2 ↦ by
        rcases hu with hu1 | hu2
        · exact mul_left_cancel₀ hu1 (by linear_combination d * h1 - b * h2)
        · exact mul_left_cancel₀ hu2 (by linear_combination a * h2 - c * h1)
      exact ⟨by rw [compP_def]; exact hdet0 hl1 hl2, by rw [compQ_def]; exact hdet0 hl1 hl3,
        by rw [compR_def]; exact hdet0 hl1 hl4, by rw [compS_def]; exact hdet0 hl2 hl3,
        by rw [compT_def]; exact hdet0 hl2 hl4, by rw [compU_def]; exact hdet0 hl3 hl4⟩
  rw [compMinorGcd_eq_gcd_minors, hmin0.1, hmin0.2.1, hmin0.2.2.1, hmin0.2.2.2.1,
    hmin0.2.2.2.2.1, hmin0.2.2.2.2.2] at hgcd1
  norm_num at hgcd1

/-- Gauss's Conclusion 4b (`main.tex:921`): if `k = 1`, then `F.content = f₁.content * f₂.content`.
-/
theorem content_eq_mul_of_isCompositeOf {F f₁ f₂ : BinaryQuadraticForm ℤ} (hfF : IsGaussForm F)
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂) (hcomp : IsCompositeOf F f₁ f₂) :
    F.content = f₁.content * f₂.content := by
  obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htrans, hgcd1⟩ := isCompositeOf_iff.mp hcomp
  have hdvd1 := content_dvd_mul_of_isTransformableWith htrans
  by_cases hzero : f₁ = 0 ∨ f₂ = 0
  · have hF0 := eq_zero_of_isComposite_zero_factor hfF hf₁ hf₂ htrans hgcd1 hzero
    rcases hzero with rfl | rfl <;> simp [hF0, content_zero]
  have hf₁0 : f₁ ≠ 0 := fun h ↦ hzero (Or.inl h)
  have hf₂0 : f₂ ≠ 0 := fun h ↦ hzero (Or.inr h)
  have hev := isTransformableWith_iff.mp htrans
  let Φ₁₄ := F.polarForm ![p₁, q₁] ![p₄, q₄]; let Φ₂₃ := F.polarForm ![p₂, q₂] ![p₃, q₃]
  have hadd : Φ₁₄ + Φ₂₃ = f₁.b * f₂.b := by
    have hpol := F.eval_add_vec ![p₁, q₁] ![p₄, q₄]
    have hpol' := F.eval_add_vec ![p₂, q₂] ![p₃, q₃]
    have hA := F.eval_add_vec ![p₁ + p₄, q₁ + q₄] ![p₂ + p₃, q₂ + q₃]
    have hD_ := F.eval_add_vec ![p₁ + p₄, q₁ + q₄] ![-(p₂ + p₃), -(q₂ + q₃)]
    have hp1 := hev 1 1 1 1; have hp2 := hev 1 (-1) 1 (-1)
    have h1 := hev 1 0 1 0; have h2 := hev 0 1 0 1; have h3 := hev 1 0 0 1; have h4 := hev 0 1 1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, polarForm_apply, mul_one, mul_zero,
      mul_neg, add_zero, zero_add, eval_def] at hpol hpol' hA hD_ hp1 hp2 h1 h2 h3 h4
    have h2' : 2 * (Φ₁₄ + Φ₂₃) = 2 * (f₁.b * f₂.b) := by
      dsimp only [Φ₁₄, Φ₂₃]
      simp only [polarForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hp1 + hp2 - hA - hD_ - 2 * hpol - 2 * hpol' - 2 * h1 - 2 * h2 -
        2 * h3 - 2 * h4
    omega
  have h4d1 : 4 * gaussDet f₁ = f₁.b ^ 2 - 4 * f₁.a * f₁.c := by
    rw [four_mul_gaussDet_eq_discrim hf₁, discrim_def, _root_.discrim]
  have h4d2 : 4 * gaussDet f₂ = f₂.b ^ 2 - 4 * f₂.a * f₂.c := by
    rw [four_mul_gaussDet_eq_discrim hf₂, discrim_def, _root_.discrim]
  have hsubsq : (Φ₁₄ - Φ₂₃) ^ 2 = (4 * gaussDet f₁) * (4 * gaussDet f₂) := by
    by_cases hD : gaussDet F ≠ 0
    · have hL := quad_sq_prop hD fun x y ↦ by
        simpa [eval_def] using comp_det_sq_left hfF hf₂ htrans x y
      have hR := quad_sq_prop hD fun x y ↦ by
        simpa [eval_def] using comp_det_sq_right hfF hf₁ htrans x y
      have hΦ : ∀ {u₁ v₁ u₂ v₂ r₁ r₂ : ℤ}, F.eval u₁ v₁ = r₁ → F.eval u₂ v₂ = r₂ →
          (F.polarForm ![u₁, v₁] ![u₂, v₂]) ^ 2 =
            4 * gaussDet F * (u₁ * v₂ - v₁ * u₂) ^ 2 + 4 * r₁ * r₂ := by
        intro u₁ v₁ u₂ v₂ r₁ r₂ hr₁ hr₂
        let M : Matrix (Fin 2) (Fin 2) ℤ := !![u₁, u₂; v₁, v₂]
        have hd := four_mul_gaussDet_eq_discrim (isGaussForm_substForm M hfF)
        rw [gaussDet_substForm M hfF, discrim_def, _root_.discrim] at hd
        have ha : (substForm M F).a = r₁ := by simpa [M, substForm_a, eval_def] using hr₁
        have hc : (substForm M F).c = r₂ := by simpa [M, substForm_c, eval_def] using hr₂
        have hb : (substForm M F).b = F.polarForm ![u₁, v₁] ![u₂, v₂] := by
          simp only [M, substForm_b, polarForm_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have hmd : M.det = u₁ * v₂ - v₁ * u₂ := by
          rw [Matrix.det_fin_two]; simp only [M, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [ha, hb, hc, hmd] at hd; linear_combination -hd
      have hΦ14 := hΦ (by simpa [eval_def] using hev 1 0 1 0)
        (by simpa [eval_def] using hev 0 1 0 1)
      have hΦ23 := hΦ (by simpa [eval_def] using hev 1 0 0 1)
        (by simpa [eval_def] using hev 0 1 1 0)
      rw [h4d1, h4d2]; have h1 := hL.2.2.2.2.1; have h2 := hR.2.2.2.2.1
      rw [compR_def, compS_def] at h1 h2
      linear_combination 2 * hΦ14 + 2 * hΦ23 - (Φ₁₄ + Φ₂₃ + f₁.b * f₂.b) * hadd +
        4 * h1 + 4 * h2 + f₁.b ^ 2 * h4d2 + f₂.b ^ 2 * h4d1
    · push Not at hD
      have eval_ne_zero : ∀ {g : BinaryQuadraticForm ℤ}, g ≠ 0 → ∃ x y : ℤ, g.eval x y ≠ 0 := by
        intro g hg0; by_contra h; push Not at h
        exact hg0 (bqf_ext_of_eval fun x y ↦ by rw [h x y, eval_zero])
      obtain ⟨x₁, y₁, hx₁⟩ := eval_ne_zero hf₁0
      obtain ⟨x₂, y₂, hx₂⟩ := eval_ne_zero hf₂0
      have hd2 : gaussDet f₂ = 0 := by
        have hsq := comp_det_sq_left hfF hf₂ htrans x₁ y₁
        rw [hD, zero_mul] at hsq
        exact (mul_eq_zero.mp hsq.symm).resolve_right (pow_ne_zero 2 hx₁)
      have hd1 : gaussDet f₁ = 0 := by
        have hsq := comp_det_sq_right hfF hf₁ htrans x₂ y₂
        rw [hD, zero_mul] at hsq
        exact (mul_eq_zero.mp hsq.symm).resolve_right (pow_ne_zero 2 hx₂)
      have hF0 : F ≠ 0 := fun h0 ↦ by
        have := hev x₁ y₁ x₂ y₂; rw [h0, eval_zero] at this
        exact hx₁ ((mul_eq_zero.mp this.symm).resolve_right hx₂)
      obtain ⟨w, u₁, u₂, hw, -, hsq⟩ := gaussForm_sq_of_det_zero hfF hF0 hD
      let l₁ := u₁ * p₁ + u₂ * q₁; let l₂ := u₁ * p₂ + u₂ * q₂
      let l₃ := u₁ * p₃ + u₂ * q₃; let l₄ := u₁ * p₄ + u₂ * q₄
      have hmain : ∀ x₁ y₁ x₂ y₂ : ℤ,
          (l₁ * x₁ * x₂ + l₂ * x₁ * y₂ + l₃ * y₁ * x₂ + l₄ * y₁ * y₂) ^ 2 =
            w * f₁.eval x₁ y₁ * f₂.eval x₂ y₂ := fun x₁ y₁ x₂ y₂ ↦ by
        have := hsq (p₁ * x₁ * x₂ + p₂ * x₁ * y₂ + p₃ * y₁ * x₂ + p₄ * y₁ * y₂)
          (q₁ * x₁ * x₂ + q₂ * x₁ * y₂ + q₃ * y₁ * x₂ + q₄ * y₁ * y₂)
        rw [hev x₁ y₁ x₂ y₂] at this; linear_combination -this
      have h10 : ∀ x₂ y₂ : ℤ, (l₁ * x₂ + l₂ * y₂) ^ 2 = w * f₁.a * f₂.eval x₂ y₂ := fun x₂ y₂ ↦ by
        simpa [eval_one_zero] using hmain 1 0 x₂ y₂
      have h01 : ∀ x₂ y₂ : ℤ, (l₃ * x₂ + l₄ * y₂) ^ 2 = w * f₁.c * f₂.eval x₂ y₂ := fun x₂ y₂ ↦ by
        simpa [eval_zero_one] using hmain 0 1 x₂ y₂
      have hcross : ∀ x₂ y₂ : ℤ, f₁.c * (l₁ * x₂ + l₂ * y₂) ^ 2 = f₁.a * (l₃ * x₂ + l₄ * y₂) ^ 2 :=
        fun x₂ y₂ ↦ by linear_combination f₁.c * h10 x₂ y₂ - f₁.a * h01 x₂ y₂
      have hfa : f₁.a * (l₁ * l₄ - l₂ * l₃) ^ 2 = 0 := by
        have := hcross l₂ (-l₁); linear_combination -this
      have hfc : f₁.c * (l₁ * l₄ - l₂ * l₃) ^ 2 = 0 := by
        have := hcross l₄ (-l₃); linear_combination this
      have hl : l₁ * l₄ - l₂ * l₃ = 0 := by
        by_cases ha1 : f₁.a ≠ 0
        · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfa).resolve_left ha1)
        · push Not at ha1
          by_cases hc1 : f₁.c ≠ 0
          · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfc).resolve_left hc1)
          · push Not at hc1; exfalso; apply hf₁0
            obtain ⟨b₁, hb₁⟩ := isGaussForm_iff.mp hf₁
            have hgb₁ : gaussB f₁ = b₁ := by simp [gaussB_def, hb₁]
            rw [gaussDet_def, hgb₁, ha1, hc1] at hd1
            have hb10 : b₁ = 0 := sq_eq_zero_iff.mp (by linear_combination hd1)
            ext <;> simp [ha1, hb₁, hb10, hc1]
      have hpol_id : ∀ a₁ a₂ b₁ b₂ : ℤ,
          w * F.polarForm ![a₁, b₁] ![a₂, b₂] =
            2 * (u₁ * a₁ + u₂ * b₁) * (u₁ * a₂ + u₂ * b₂) := fun a₁ a₂ b₁ b₂ ↦ by
        have he := F.eval_add_vec ![a₁, b₁] ![a₂, b₂]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he
        have hs := hsq (a₁ + a₂) (b₁ + b₂); have h1 := hsq a₁ b₁; have h2 := hsq a₂ b₂
        linear_combination -w * he + hs - h1 - h2
      have hdiff : w * (Φ₁₄ - Φ₂₃) = 2 * (l₁ * l₄ - l₂ * l₃) := by
        dsimp only [Φ₁₄, Φ₂₃]; linear_combination hpol_id p₁ p₄ q₁ q₄ - hpol_id p₂ p₃ q₂ q₃
      rw [hl, mul_zero] at hdiff
      have hΦeq : Φ₁₄ = Φ₂₃ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hw)
      rw [hΦeq, hd1, hd2]; norm_num
  set m₁ : ℤ := (f₁.content : ℤ); set m₂ : ℤ := (f₂.content : ℤ)
  obtain ⟨u₁, hu₁⟩ := f₁.content_dvd_a; obtain ⟨v₁, hv₁⟩ := f₁.content_dvd_b
  obtain ⟨w₁, hw₁⟩ := f₁.content_dvd_c; obtain ⟨u₂, hu₂⟩ := f₂.content_dvd_a
  obtain ⟨v₂, hv₂⟩ := f₂.content_dvd_b; obtain ⟨w₂, hw₂⟩ := f₂.content_dvd_c
  have hsubsq2 : (Φ₁₄ - Φ₂₃) ^ 2 =
      (m₁ * m₂) ^ 2 * ((v₁ ^ 2 - 4 * u₁ * w₁) * (v₂ ^ 2 - 4 * u₂ * w₂)) := by
    rw [hsubsq, h4d1, h4d2, hu₁, hv₁, hw₁, hu₂, hv₂, hw₂]; ring
  have hsub_dvd : m₁ * m₂ ∣ Φ₁₄ - Φ₂₃ := by
    have hnat : (f₁.content * f₂.content) ^ 2 ∣ (Φ₁₄ - Φ₂₃).natAbs ^ 2 := by
      have hz := congrArg Int.natAbs hsubsq2
      simp only [m₁, m₂, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at hz; exact ⟨_, hz⟩
    simpa [m₁, m₂] using Int.natCast_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hnat)
  have hmne : m₁ * m₂ ≠ 0 := mul_ne_zero
    (Int.natCast_ne_zero.mpr ((f₁.content_pos_iff).mpr hf₁0).ne')
    (Int.natCast_ne_zero.mpr ((f₂.content_pos_iff).mpr hf₂0).ne')
  obtain ⟨Y, hY⟩ := hsub_dvd; set X := v₁ * v₂
  have hX : Φ₁₄ + Φ₂₃ = (m₁ * m₂) * X := by rw [hadd, hv₁, hv₂]; dsimp only [X]; ring
  have hXY2 : (X - Y) * (X + Y) =
      4 * (u₁ * w₁ * v₂ ^ 2 + v₁ ^ 2 * u₂ * w₂ - 4 * u₁ * w₁ * u₂ * w₂) :=
    mul_left_cancel₀ (pow_ne_zero 2 hmne) <| by
      calc (m₁ * m₂) ^ 2 * ((X - Y) * (X + Y))
          = ((m₁ * m₂) * X) ^ 2 - ((m₁ * m₂) * Y) ^ 2 := by ring
        _ = (Φ₁₄ + Φ₂₃) ^ 2 - (Φ₁₄ - Φ₂₃) ^ 2 := by rw [← hX, ← hY]
        _ = (m₁ * m₂) ^ 2 *
            (4 * (u₁ * w₁ * v₂ ^ 2 + v₁ ^ 2 * u₂ * w₂ - 4 * u₁ * w₁ * u₂ * w₂)) := by
          rw [hadd, hv₁, hv₂, hsubsq2]; ring
  obtain ⟨⟨s, hs⟩, ⟨r, hr⟩⟩ := two_dvd_sub_add_of_dvd (x := X) (y := Y)
    ⟨2 * (u₁ * w₁ * v₂ ^ 2 + v₁ ^ 2 * u₂ * w₂ - 4 * u₁ * w₁ * u₂ * w₂),
      by linear_combination hXY2⟩
  have h14 : (f₁.content * f₂.content : ℤ) ∣ Φ₁₄ := ⟨r, by
    simpa [m₁, m₂] using mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) <| by
      have h2 : 2 * Φ₁₄ = (m₁ * m₂) * (X + Y) := by
        rw [show (m₁ * m₂) * (X + Y) = m₁ * m₂ * X + m₁ * m₂ * Y by ring, ← hX, ← hY]; ring
      rw [hr] at h2; linear_combination h2⟩
  have h23 : (f₁.content * f₂.content : ℤ) ∣ Φ₂₃ := ⟨s, by
    simpa [m₁, m₂] using mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) <| by
      have h2 : 2 * Φ₂₃ = (m₁ * m₂) * (X - Y) := by
        rw [show (m₁ * m₂) * (X - Y) = m₁ * m₂ * X - m₁ * m₂ * Y by ring, ← hX, ← hY]; ring
      rw [hs] at h2; linear_combination h2⟩
  have hm_dvd := minor_sq_mul_content_dvd htrans h14 h23
  have hdvd_gcd := Int.dvd_gcd (hm_dvd (compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (by simp))
    (nat_dvd_gcd_of_dvd (hm_dvd (compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (by simp))
      (nat_dvd_gcd_of_dvd (hm_dvd (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (by simp))
        (nat_dvd_gcd_of_dvd (hm_dvd (compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (by simp))
          (nat_dvd_gcd_of_dvd (hm_dvd (compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (by simp))
            (hm_dvd (compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) (by simp))))))
  rw [gcd_sq_mul, gcd_sq_mul_nat, gcd_sq_mul_nat, gcd_sq_mul_nat, gcd_sq_mul_nat,
    ← compMinorGcd_eq_gcd_minors, hgcd1, one_pow, one_mul] at hdvd_gcd
  exact Nat.dvd_antisymm hdvd1 hdvd_gcd

/-! ### Degenerate `D = 0` and `d₁ = d₂ = 0` counterexamples -/

/-- Counterexample (`D = 0`): `(0, 0, 0)` transforms into `(0, 0, 0) * (1, 0, 1)`. -/
theorem not_conclusion1_of_det_zero :
    ∃ (F f₁ f₂ : BinaryQuadraticForm ℤ) (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ),
      IsGaussForm F ∧ IsGaussForm f₁ ∧ IsGaussForm f₂ ∧
      IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧
      gaussDet F = 0 ∧ gaussDet f₂ = -1 ∧
      ¬ ∃ n₂ : ℚ, (gaussDet f₂ : ℚ) = gaussDet F * n₂ ^ 2 := by
  refine ⟨gaussForm 0 0 0, gaussForm 0 0 0, gaussForm 1 0 1, 0, 0, 0, 0, 0, 0, 0, 0,
    isGaussForm_gaussForm _ _ _, isGaussForm_gaussForm _ _ _, isGaussForm_gaussForm _ _ _,
    by rw [isTransformableWith_iff]; intro x₁ y₁ x₂ y₂; simp, by simp, by simp, ?_⟩
  rintro ⟨n₂, hn⟩; norm_num at hn

/-- Counterexample (`d₁ = d₂ = 0`): `(1, 0, -1)` (`D = 1`) transforms into
`(1, 0, 0) * (1, 0, 0)` (`d₁ = d₂ = 0`), showing `|D| > gcd(d₁ m₂², d₂ m₁²)` when both factor
determinants vanish. -/
theorem not_conclusion2_of_det_zero :
    ∃ F f₁ f₂ : BinaryQuadraticForm ℤ,
      IsGaussForm F ∧ IsGaussForm f₁ ∧ IsGaussForm f₂ ∧
      IsTransformableInto F f₁ f₂ ∧ gaussDet F = 1 ∧
      Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2)
        (gaussDet f₂ * (f₁.content : ℤ) ^ 2) < (gaussDet F).natAbs := by
  refine ⟨gaussForm 1 0 (-1), gaussForm 1 0 0, gaussForm 1 0 0,
    isGaussForm_gaussForm _ _ _, isGaussForm_gaussForm _ _ _, isGaussForm_gaussForm _ _ _,
    isTransformableInto_iff.mpr ⟨1, 0, 0, 0, 0, 0, 0, 0, ?_⟩, ?_, ?_⟩
  · rw [isTransformableWith_iff]; intro x₁ y₁ x₂ y₂; simp; ring
  · simp
  · simp

/-- Counterexample (`D = 0`): `(1, 0, 0)` transforms into `(1, 0, 0) * (1, 0, 0)` with `k = 1`
yet `gcd(K₂, K₁) = 0 ≠ 1`. -/
theorem not_conclusion3_of_det_zero :
    ∃ (F f₁ f₂ : BinaryQuadraticForm ℤ) (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ α₁ β₁ γ₁ α₂ β₂ γ₂ : ℤ),
      IsGaussForm F ∧ IsGaussForm f₁ ∧ IsGaussForm f₂ ∧
      IsTransformableWith F f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ ∧ gaussDet F = 0 ∧
      α₁ * f₁.a + β₁ * f₁.b + γ₁ * f₁.c = f₁.content ∧
      α₂ * f₂.a + β₂ * f₂.b + γ₂ * f₂.c = f₂.content ∧
      compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 1 ∧
      Int.gcd
        (α₁ * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
          β₁ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
          γ₁ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
        (α₂ * compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
          β₂ * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
          γ₂ * compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) ≠
        compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
  refine ⟨gaussForm 1 0 0, gaussForm 1 0 0, gaussForm 1 0 0,
    1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0,
    isGaussForm_gaussForm _ _ _, isGaussForm_gaussForm _ _ _, isGaussForm_gaussForm _ _ _,
    by rw [isTransformableWith_iff]; intro x₁ y₁ x₂ y₂; simp; ring,
    by simp, by simp [content_def], by simp [content_def], by simp [compMinorGcd_def],
    by simp [compMinorGcd_def, compP_def, compQ_def, compR_def, compS_def, compT_def, compU_def]⟩

end Papers.arxiv_2103_17036
