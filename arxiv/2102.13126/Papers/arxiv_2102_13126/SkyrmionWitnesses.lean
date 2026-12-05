module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Hu, Thomas Machon, "Stability of
   highly-twisted Skyrmions from contact topology", arXiv:2102.13126 (v1),
   https://arxiv.org/abs/2102.13126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13126.SkyrmionCharge

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth Compactly Supported $n\pi$-Skyrmion and $2\pi$-Skyrmionium Witnesses

Continuation of `Papers.arxiv_2102_13126.SkyrmionCharge`, constructing smooth compactly
supported radial witnesses for Section 3 (`main.tex:245, 253`, ``,
``) of Yichen Hu and Thomas Machon, *"Stability of highly-twisted Skyrmions from
contact topology"* (`arXiv:2102.13126v1`), under standard Lean axioms:

1. **Rational-pair radial Skyrmion ansatz**: `rationalPairField`, `contDiff_rationalPairField`,
   `norm_rationalPairField_eq_one`, and `blochHelicity_rationalPairField`.
2. **Smooth compactly supported $2k\pi$-Skyrmions and $2\pi$-Skyrmionium**:
   `evenTwistedSkyrmion`, `smoothSkyrmionium`, `isIsolatedChiralSkyrmion_smoothSkyrmionium`, and
   `skyrmionCharge_smoothSkyrmionium_regions`.
3. **Existence of smooth compactly supported nested $n\pi$-Skyrmions for all $n \ge 1$**:
   `exists_smooth_nested_nPi_skyrmion`.

## Main declarations

- `Papers.arxiv_2102_13126.rationalPairField`,
  `Papers.arxiv_2102_13126.contDiff_rationalPairField`,
  `Papers.arxiv_2102_13126.norm_rationalPairField_eq_one`,
  `Papers.arxiv_2102_13126.blochHelicity_rationalPairField`.
- `Papers.arxiv_2102_13126.evenTwistedSkyrmion`,
  `Papers.arxiv_2102_13126.smoothSkyrmionium`,
  `Papers.arxiv_2102_13126.isIsolatedChiralSkyrmion_smoothSkyrmionium`,
  `Papers.arxiv_2102_13126.skyrmionCharge_smoothSkyrmionium_regions`,
  `Papers.arxiv_2102_13126.exists_smooth_nested_nPi_skyrmion`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.13126v1`):
- `main.tex:245, 253`, ``, ``: `rationalPairField`,
  `evenTwistedSkyrmion`, `smoothSkyrmionium`, `isIsolatedChiralSkyrmion_smoothSkyrmionium`,
  `skyrmionCharge_smoothSkyrmionium_regions`, `exists_smooth_nested_nPi_skyrmion`.

## Formalization notes

See `Papers/arxiv_2102_13126/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2102_13126.SkyrmionCharge` for the regional-charge orientation and
$\tau$-independence notes (`main.tex:249, 253`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13126

open MeasureTheory Metric Set TopologicalSpace WithLp
open scoped ContDiff Manifold RealInnerProductSpace Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

private lemma norm_sq_eucl2' (p : Euc2) : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma neg_one_pow_two_mul' (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_two_mul_add_one' (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul', one_mul]

private lemma le_of_mono_nat' {f : ℕ → ℝ} {n : ℕ} (hf : ∀ j < n, f j ≤ f (j + 1))
    {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) : f a ≤ f b := by
  have hdiff : ∀ d, a + d ≤ n → f a ≤ f (a + d) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih => intro had; exact (ih (by omega)).trans (hf (a + d) (by omega))
  have h := hdiff (b - a) (by omega); rwa [Nat.add_sub_of_le hab] at h

private lemma pos_of_strictMono_nat' {f : ℕ → ℝ} {n : ℕ} (hf0 : 0 ≤ f 0)
    (hf : ∀ j < n, f j < f (j + 1)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < f j := by
  induction j, hj1 using Nat.le_induction with
  | base => exact hf0.trans_lt (hf 0 (by omega))
  | succ m hm ih => exact (ih (by omega)).trans (hf m (by omega))

private lemma circlePt_zero_coords' (r θ : ℝ) :
    PaperLib.EuclideanSpace.circlePt (0 : Euc2) r θ 0 = r * Real.cos θ ∧
    PaperLib.EuclideanSpace.circlePt (0 : Euc2) r θ 1 = r * Real.sin θ ∧
    PaperLib.EuclideanSpace.circlePt (0 : Euc2) r θ 0 ^ 2 +
      PaperLib.EuclideanSpace.circlePt (0 : Euc2) r θ 1 ^ 2 = r ^ 2 := by
  have h0 : PaperLib.EuclideanSpace.circlePt (0 : Euc2) r θ 0 = r * Real.cos θ := by
    simp [PaperLib.EuclideanSpace.circlePt_eq]
  have h1 : PaperLib.EuclideanSpace.circlePt (0 : Euc2) r θ 1 = r * Real.sin θ := by
    simp [PaperLib.EuclideanSpace.circlePt_eq]
  refine ⟨h0, h1, ?_⟩; rw [h0, h1]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Rational-pair radial Skyrmion ansatz
$\mathbf{v}_{P,Q}(x,y) = \frac{1}{Q(s)^2 + s P(s)^2}(2 P(s) Q(s) y,\; -2 P(s) Q(s) x,\;
Q(s)^2 - s P(s)^2)$ with $s = x^2 + y^2$, extending `stereographicBlochField` across both poles. -/
def rationalPairField (P Q : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := p 0 ^ 2 + p 1 ^ 2
  let d := Q s ^ 2 + s * P s ^ 2
  toLp 2 ![2 * P s * Q s * p 1 / d, -(2 * P s * Q s * p 0) / d, (Q s ^ 2 - s * P s ^ 2) / d]

/-- Definitional unfolding of `rationalPairField`. -/
theorem rationalPairField_def (P Q : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rationalPairField P Q p =
      let s := p 0 ^ 2 + p 1 ^ 2
      let d := Q s ^ 2 + s * P s ^ 2
      toLp 2
        ![2 * P s * Q s * p 1 / d, -(2 * P s * Q s * p 0) / d, (Q s ^ 2 - s * P s ^ 2) / d] := by
  rfl

@[simp]
theorem rationalPairField_apply_zero (P Q : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rationalPairField P Q p 0 =
      2 * P (p 0 ^ 2 + p 1 ^ 2) * Q (p 0 ^ 2 + p 1 ^ 2) * p 1 /
        (Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 + (p 0 ^ 2 + p 1 ^ 2) * P (p 0 ^ 2 + p 1 ^ 2) ^ 2) := by
  rfl

@[simp]
theorem rationalPairField_apply_one (P Q : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rationalPairField P Q p 1 =
      -(2 * P (p 0 ^ 2 + p 1 ^ 2) * Q (p 0 ^ 2 + p 1 ^ 2) * p 0) /
        (Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 + (p 0 ^ 2 + p 1 ^ 2) * P (p 0 ^ 2 + p 1 ^ 2) ^ 2) := by
  rfl

@[simp]
theorem rationalPairField_apply_two (P Q : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    rationalPairField P Q p 2 =
      (Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2) * P (p 0 ^ 2 + p 1 ^ 2) ^ 2) /
        (Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 + (p 0 ^ 2 + p 1 ^ 2) * P (p 0 ^ 2 + p 1 ^ 2) ^ 2) := by
  rfl

/-- Smoothness of `rationalPairField P Q` whenever `P, Q` are $C^\infty$ and
$Q(s)^2 + s P(s)^2 \neq 0$ for all $s \ge 0$. -/
theorem contDiff_rationalPairField {P Q : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hd : ∀ s ≥ 0, Q s ^ 2 + s * P s ^ 2 ≠ 0) :
    ContDiff ℝ ∞ (rationalPairField P Q) := by
  have hc0 : ContDiff ℝ ∞ (fun p : Euc2 ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hc1 : ContDiff ℝ ∞ (fun p : Euc2 ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hs : ContDiff ℝ ∞ (fun p : Euc2 ↦ p 0 ^ 2 + p 1 ^ 2) := (hc0.pow 2).add (hc1.pow 2)
  have hPs := hP.comp hs
  have hQs := hQ.comp hs
  have hD := (hQs.pow 2).add (hs.mul (hPs.pow 2))
  have hD_ne : ∀ p : Euc2,
      Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 + (p 0 ^ 2 + p 1 ^ 2) * P (p 0 ^ 2 + p 1 ^ 2) ^ 2 ≠ 0 :=
    fun p ↦ hd (p 0 ^ 2 + p 1 ^ 2) (by positivity)
  let toLp3 : (Fin 3 → ℝ) →L[ℝ] Euc3 :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine toLp3.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (((contDiff_const.mul hPs).mul hQs).mul hc1).div hD hD_ne
  · exact ((((contDiff_const.mul hPs).mul hQs).mul hc0).neg).div hD hD_ne
  · exact ((hQs.pow 2).sub (hs.mul (hPs.pow 2))).div hD hD_ne

/-- Unit-norm preservation for `rationalPairField P Q` whenever $Q(s)^2 + s P(s)^2 \neq 0$. -/
theorem norm_rationalPairField_eq_one {P Q : ℝ → ℝ}
    (hd : ∀ s ≥ 0, Q s ^ 2 + s * P s ^ 2 ≠ 0) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖rationalPairField P Q p‖ = 1 := by
  have hD_ne := hd (p 0 ^ 2 + p 1 ^ 2) (by positivity)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, rationalPairField_apply_zero, rationalPairField_apply_one,
    rationalPairField_apply_two, one_pow]
  field_simp; ring

private lemma rationalPairField_pole_avoidance {P Q : ℝ → ℝ} {s : ℝ}
    (hD : Q s ^ 2 + s * P s ^ 2 ≠ 0) :
    (Q s ≠ 0 → 1 + (1 : ℝ) * ((Q s ^ 2 - s * P s ^ 2) / (Q s ^ 2 + s * P s ^ 2)) ≠ 0) ∧
    (0 < s → P s ≠ 0 →
      1 + (-1 : ℝ) * ((Q s ^ 2 - s * P s ^ 2) / (Q s ^ 2 + s * P s ^ 2)) ≠ 0) := by
  refine ⟨fun hQ ↦ ?_, fun hs hP ↦ ?_⟩
  · have h : 1 + (1 : ℝ) * ((Q s ^ 2 - s * P s ^ 2) / (Q s ^ 2 + s * P s ^ 2)) =
        2 * Q s ^ 2 / (Q s ^ 2 + s * P s ^ 2) := by field_simp; ring
    rw [h]; exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hQ)) hD
  · have h : 1 + (-1 : ℝ) * ((Q s ^ 2 - s * P s ^ 2) / (Q s ^ 2 + s * P s ^ 2)) =
        2 * s * P s ^ 2 / (Q s ^ 2 + s * P s ^ 2) := by field_simp; ring
    rw [h]; exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') (pow_ne_zero 2 hP)) hD

private lemma rationalPairField_sincos_winding_one {θ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : Real.cos (θ (r ^ 2)) ^ 2 - r ^ 2 * Real.sin (θ (r ^ 2)) ^ 2 = 0) :
    equatorialWindingNumber
      (rationalPairField (fun s ↦ Real.sin (θ s)) (fun s ↦ Real.cos (θ s))) 0 r = (1 : ℤ) := by
  have hsc := Real.sin_sq_add_cos_sq (θ (r ^ 2))
  have hcos_ne : Real.cos (θ (r ^ 2)) ≠ 0 := fun hc ↦ by
    rw [hc, zero_pow two_ne_zero] at hsc hg; nlinarith [sq_pos_of_pos hr]
  have hsin_ne : Real.sin (θ (r ^ 2)) ≠ 0 := fun hs ↦ by
    rw [hs, zero_pow two_ne_zero] at hg; exact hcos_ne (sq_eq_zero_iff.mp (by linarith))
  have hD_ne : Real.cos (θ (r ^ 2)) ^ 2 + r ^ 2 * Real.sin (θ (r ^ 2)) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hcos_ne) (by positivity)).ne'
  rw [Int.cast_one]; refine equatorialWindingNumber_radial_circle
    (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hsin_ne) hcos_ne) hr.ne')
      hD_ne) fun φ ↦ ?_
  obtain ⟨hc0, hc1, hcs⟩ := circlePt_zero_coords' r φ
  rw [rationalPairField_apply_zero, rationalPairField_apply_one, hcs, hc0, hc1]
  exact ⟨by ring, by ring⟩

private lemma rationalPairField_unitVertical_of_sin_zero {P Q : ℝ → ℝ} {p : Euc2}
    (hP : P (p 0 ^ 2 + p 1 ^ 2) = 0) (hQ : Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 = 1) :
    rationalPairField P Q p = unitVertical := by
  ext i; fin_cases i
  · change (rationalPairField P Q p) 0 = unitVertical 0
    rw [rationalPairField_apply_zero, hP, unitVertical_apply_zero]; ring
  · change (rationalPairField P Q p) 1 = unitVertical 1
    rw [rationalPairField_apply_one, hP, unitVertical_apply_one]; ring
  · change (rationalPairField P Q p) 2 = unitVertical 2
    rw [rationalPairField_apply_two, hP, hQ, unitVertical_apply_two]; ring

private lemma partialDeriv2_coord_of_hasDerivAt {v : Euc2 → Euc3} {p : Euc2}
    (hv : DifferentiableAt ℝ v p) {i : Fin 2} {k : Fin 3} {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ v (p + t • EuclideanSpace.basisFun (Fin 2) ℝ i) k) d 0) :
    EuclideanSpace.partialDeriv2 v i p k = d := by
  rw [EuclideanSpace.partialDeriv2_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.basisFun (Fin 2) ℝ i)).const_add p
  have hv0 : HasFDerivAt v (fderiv ℝ v p)
      (p + (0 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ i) := by simpa using hv.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k)
        (v (p + t • EuclideanSpace.basisFun (Fin 2) ℝ i)))
      (fderiv ℝ v p (EuclideanSpace.basisFun (Fin 2) ℝ i) k) 0 := by
    simpa [Function.comp_def] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hv0.comp_hasDerivAt (0 : ℝ) h1))
  exact h2.unique hd

private lemma rationalPairField_eq_smul_basis (P Q : ℝ → ℝ) :
    rationalPairField P Q = fun q ↦
      rationalPairField P Q q 0 • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      rationalPairField P Q q 1 • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      rationalPairField P Q q 2 • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  ext q i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- **Exact rational Bloch helicity formula for `rationalPairField P Q`**: at any point `p`
where `P` and `Q` are differentiable at $s = p_0^2 + p_1^2$ and $D(s) = Q(s)^2 + s P(s)^2 \neq 0$,
$$\mathrm{blochHelicity}(\mathbf{v}_{P,Q})(p) =
  \frac{-4 P(s) Q(s)^3 + 4 s (P(s) Q'(s) - P'(s) Q(s)) D(s)}{D(s)^2}.$$ -/
theorem blochHelicity_rationalPairField {P Q : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hP : DifferentiableAt ℝ P (p 0 ^ 2 + p 1 ^ 2))
    (hQ : DifferentiableAt ℝ Q (p 0 ^ 2 + p 1 ^ 2))
    (hd : Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 +
      (p 0 ^ 2 + p 1 ^ 2) * P (p 0 ^ 2 + p 1 ^ 2) ^ 2 ≠ 0) :
    EuclideanSpace.blochHelicity (rationalPairField P Q) p =
      (-4 * P (p 0 ^ 2 + p 1 ^ 2) * Q (p 0 ^ 2 + p 1 ^ 2) ^ 3 +
        4 * (p 0 ^ 2 + p 1 ^ 2) *
          (P (p 0 ^ 2 + p 1 ^ 2) * deriv Q (p 0 ^ 2 + p 1 ^ 2) -
            deriv P (p 0 ^ 2 + p 1 ^ 2) * Q (p 0 ^ 2 + p 1 ^ 2)) *
          (Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 +
            (p 0 ^ 2 + p 1 ^ 2) * P (p 0 ^ 2 + p 1 ^ 2) ^ 2)) /
        (Q (p 0 ^ 2 + p 1 ^ 2) ^ 2 +
          (p 0 ^ 2 + p 1 ^ 2) * P (p 0 ^ 2 + p 1 ^ 2) ^ 2) ^ 2 := by
  have hv_diff : DifferentiableAt ℝ (rationalPairField P Q) p := by
    rw [rationalPairField_eq_smul_basis]
    have hc0 : DifferentiableAt ℝ (fun q : Euc2 ↦ q 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt
    have hc1 : DifferentiableAt ℝ (fun q : Euc2 ↦ q 1) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt
    have hs := (hc0.pow 2).add (hc1.pow 2)
    have hPs := hP.comp p hs
    have hQs := hQ.comp p hs
    have hD := (hQs.pow 2).add (hs.mul (hPs.pow 2))
    have hd_inv : DifferentiableAt ℝ
        (fun q : Euc2 ↦
          (Q (q 0 ^ 2 + q 1 ^ 2) ^ 2 +
            (q 0 ^ 2 + q 1 ^ 2) * P (q 0 ^ 2 + q 1 ^ 2) ^ 2)⁻¹) p :=
      (hasDerivAt_inv hd).differentiableAt.comp p hD
    have hf0 : DifferentiableAt ℝ (fun q : Euc2 ↦ rationalPairField P Q q 0) p := by
      simp only [rationalPairField_apply_zero, div_eq_mul_inv]
      exact ((((differentiableAt_const (2 : ℝ)).mul hPs).mul hQs).mul hc1).mul hd_inv
    have hf1 : DifferentiableAt ℝ (fun q : Euc2 ↦ rationalPairField P Q q 1) p := by
      simp only [rationalPairField_apply_one, div_eq_mul_inv]
      exact (((((differentiableAt_const (2 : ℝ)).mul hPs).mul hQs).mul hc0).neg).mul hd_inv
    have hf2 : DifferentiableAt ℝ (fun q : Euc2 ↦ rationalPairField P Q q 2) p := by
      simp only [rationalPairField_apply_two, div_eq_mul_inv]
      exact ((hQs.pow 2).sub (hs.mul (hPs.pow 2))).mul hd_inv
    exact ((hf0.smul_const _).add (hf1.smul_const _)).add (hf2.smul_const _)
  have hpd (i : Fin 2) :
      let s₀ := p 0 ^ 2 + p 1 ^ 2
      let ds : ℝ := 2 * p 0 * (if i = 0 then 1 else 0) + 2 * p 1 * (if i = 1 then 1 else 0)
      let dD : ℝ := (2 * Q s₀ * deriv Q s₀ + P s₀ ^ 2 + 2 * s₀ * P s₀ * deriv P s₀) * ds
      EuclideanSpace.partialDeriv2 (rationalPairField P Q) i p 0 =
        (((2 * deriv P s₀ * ds * Q s₀ + 2 * P s₀ * (deriv Q s₀ * ds)) * p 1 +
          2 * P s₀ * Q s₀ * (if i = 1 then 1 else 0)) * (Q s₀ ^ 2 + s₀ * P s₀ ^ 2) -
          2 * P s₀ * Q s₀ * p 1 * dD) / (Q s₀ ^ 2 + s₀ * P s₀ ^ 2) ^ 2 ∧
      EuclideanSpace.partialDeriv2 (rationalPairField P Q) i p 1 =
        (-((2 * deriv P s₀ * ds * Q s₀ + 2 * P s₀ * (deriv Q s₀ * ds)) * p 0 +
          2 * P s₀ * Q s₀ * (if i = 0 then 1 else 0)) * (Q s₀ ^ 2 + s₀ * P s₀ ^ 2) -
          -(2 * P s₀ * Q s₀ * p 0) * dD) / (Q s₀ ^ 2 + s₀ * P s₀ ^ 2) ^ 2 ∧
      EuclideanSpace.partialDeriv2 (rationalPairField P Q) i p 2 =
        ((2 * Q s₀ * (deriv Q s₀ * ds) - (ds * P s₀ ^ 2 + s₀ * (2 * P s₀ * (deriv P s₀ * ds)))) *
          (Q s₀ ^ 2 + s₀ * P s₀ ^ 2) - (Q s₀ ^ 2 - s₀ * P s₀ ^ 2) * dD) /
          (Q s₀ ^ 2 + s₀ * P s₀ ^ 2) ^ 2 := by
    intro s₀ ds dD
    let γ : ℝ → Euc2 := fun t ↦ p + t • EuclideanSpace.basisFun (Fin 2) ℝ i
    have h0 : HasDerivAt (fun t ↦ γ t 0) (if i = 0 then 1 else 0) 0 := by
      fin_cases i
      · simpa [γ, EuclideanSpace.basisFun_apply] using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
      · simpa [γ, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (p 0)
    have h1 : HasDerivAt (fun t ↦ γ t 1) (if i = 1 then 1 else 0) 0 := by
      fin_cases i
      · simpa [γ, EuclideanSpace.basisFun_apply] using hasDerivAt_const (0 : ℝ) (p 1)
      · simpa [γ, EuclideanSpace.basisFun_apply] using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have hp0 : γ 0 0 = p 0 := by simp [γ]
    have hp1 : γ 0 1 = p 1 := by simp [γ]
    have hs_d : HasDerivAt (fun t ↦ γ t 0 ^ 2 + γ t 1 ^ 2) ds 0 := by
      have hsq0 := h0.pow 2; simp only [hp0] at hsq0
      have hsq1 := h1.pow 2; simp only [hp1] at hsq1
      convert hsq0.add hsq1 using 1; simp only [ds]; ring
    have hs0 : γ 0 0 ^ 2 + γ 0 1 ^ 2 = s₀ := by simp [γ, s₀]
    have hP0 : HasDerivAt P (deriv P s₀) (γ 0 0 ^ 2 + γ 0 1 ^ 2) := by rw [hs0]; exact hP.hasDerivAt
    have hQ0 : HasDerivAt Q (deriv Q s₀) (γ 0 0 ^ 2 + γ 0 1 ^ 2) := by rw [hs0]; exact hQ.hasDerivAt
    have hP_d : HasDerivAt (fun t ↦ P (γ t 0 ^ 2 + γ t 1 ^ 2)) (deriv P s₀ * ds) 0 :=
      hP0.comp (0 : ℝ) hs_d
    have hQ_d : HasDerivAt (fun t ↦ Q (γ t 0 ^ 2 + γ t 1 ^ 2)) (deriv Q s₀ * ds) 0 :=
      hQ0.comp (0 : ℝ) hs_d
    have hP_val : P (γ 0 0 ^ 2 + γ 0 1 ^ 2) = P s₀ := by rw [hs0]
    have hQ_val : Q (γ 0 0 ^ 2 + γ 0 1 ^ 2) = Q s₀ := by rw [hs0]
    have hD_d : HasDerivAt (fun t ↦ Q (γ t 0 ^ 2 + γ t 1 ^ 2) ^ 2 +
        (γ t 0 ^ 2 + γ t 1 ^ 2) * P (γ t 0 ^ 2 + γ t 1 ^ 2) ^ 2) dD 0 := by
      have hQ2 := hQ_d.pow 2; simp only [hQ_val] at hQ2
      have hP2 := hP_d.pow 2; simp only [hP_val] at hP2
      have hmul := hs_d.mul hP2; simp only [Pi.pow_apply, hs0] at hmul
      convert hQ2.add hmul using 1; simp only [dD]; ring
    have hd' : Q (γ 0 0 ^ 2 + γ 0 1 ^ 2) ^ 2 +
        (γ 0 0 ^ 2 + γ 0 1 ^ 2) * P (γ 0 0 ^ 2 + γ 0 1 ^ 2) ^ 2 ≠ 0 := by rw [hs0]; exact hd
    refine ⟨partialDeriv2_coord_of_hasDerivAt hv_diff ?_,
      partialDeriv2_coord_of_hasDerivAt hv_diff ?_,
      partialDeriv2_coord_of_hasDerivAt hv_diff ?_⟩
    · simp only [rationalPairField_apply_zero]
      have hq := (((hP_d.const_mul 2).mul hQ_d).mul h1).div hD_d hd'
      dsimp only [Pi.mul_apply] at hq
      simp only [hs0] at hq
      simp only [hp1] at hq
      convert hq using 1; ring
    · simp only [rationalPairField_apply_one]
      have hq := (((((hP_d.const_mul 2).mul hQ_d).mul h0).neg)).div hD_d hd'
      dsimp only [Pi.neg_apply, Pi.mul_apply] at hq
      simp only [hs0] at hq
      simp only [hp0] at hq
      convert hq using 1; ring
    · simp only [rationalPairField_apply_two]
      have hQ2 := hQ_d.pow 2; simp only [hQ_val] at hQ2
      have hP2 := hP_d.pow 2; simp only [hP_val] at hP2
      have hmul := hs_d.mul hP2; simp only [Pi.pow_apply, hs0] at hmul
      have hq := (hQ2.sub hmul).div hD_d hd'
      dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hq
      simp only [hs0] at hq
      convert hq using 1; ring
  obtain ⟨_, hd01, hd02⟩ := hpd 0
  obtain ⟨hd10, _, hd12⟩ := hpd 1
  rw [EuclideanSpace.blochHelicity_apply, hd01, hd02, hd10, hd12,
    rationalPairField_apply_zero, rationalPairField_apply_one, rationalPairField_apply_two]
  have h01 : (if (0 : Fin 2) = 1 then (1 : ℝ) else 0) = 0 :=
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
  have h10 : (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 0 :=
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))
  have h00 : (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have h11 : (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 1 :=
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  rw [h01, h10, h00, h11]
  set x := p 0; set y := p 1; set s := x ^ 2 + y ^ 2
  set p0 := P s; set q0 := Q s; set dp := deriv P s; set dq := deriv Q s
  set D := q0 ^ 2 + s * p0 ^ 2
  have hD_ne : D ≠ 0 := hd
  change (2 * p0 * q0 * y / D) * _ - (-(2 * p0 * q0 * x) / D) * _ +
      ((q0 ^ 2 - s * p0 ^ 2) / D) * (_ - _) =
    (-4 * p0 * q0 ^ 3 + 4 * s * (p0 * dq - dp * q0) * D) / D ^ 2
  field_simp; dsimp only [D, s]; ring

private noncomputable def steepTransition (M s : ℝ) : ℝ :=
  expNegInvGlue (s / M) / (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M))

private lemma steepTransition_den_pos {M s : ℝ} (hM : 0 < M) :
    0 < expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M) := by
  by_cases hs : 0 < s
  · exact add_pos_of_pos_of_nonneg
      (expNegInvGlue.pos_of_pos (div_pos hs hM)) (expNegInvGlue.nonneg _)
  · push Not at hs
    exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (div_pos (by linarith) hM))

private lemma steepTransition_contDiff {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ ∞ (steepTransition M) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.div_const M)).div
    ((expNegInvGlue.contDiff.comp (contDiff_id.div_const M)).add
      (expNegInvGlue.contDiff.comp ((contDiff_const.sub contDiff_id).div_const M)))
    fun _ ↦ (steepTransition_den_pos hM).ne'

private lemma steepTransition_zero_of_nonpos {M s : ℝ} (hM : 0 < M) (hs : s ≤ 0) :
    steepTransition M s = 0 := by
  simp [steepTransition, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hM.le)]

private lemma steepTransition_one_of_one_le {M s : ℝ} (hM : 0 < M) (hs : 1 ≤ s) :
    steepTransition M s = 1 := by
  have h0 : expNegInvGlue ((1 - s) / M) = 0 :=
    expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le)
  have hpos : 0 < expNegInvGlue (s / M) := expNegInvGlue.pos_of_pos (div_pos (by linarith) hM)
  simp [steepTransition, h0, div_self hpos.ne']

private lemma steepTransition_pos_of_pos {M s : ℝ} (hM : 0 < M) (hs : 0 < s) :
    0 < steepTransition M s :=
  div_pos (expNegInvGlue.pos_of_pos (div_pos hs hM)) (steepTransition_den_pos hM)

private lemma steepTransition_lt_one_of_lt_one {M s : ℝ} (hM : 0 < M) (hs : s < 1) :
    steepTransition M s < 1 := by
  rw [steepTransition, div_lt_one (steepTransition_den_pos hM)]
  linarith [expNegInvGlue.pos_of_pos (div_pos (sub_pos.mpr hs) hM)]

private lemma hasDerivAt_steepTransition {M s : ℝ} (hM : 0 < M) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (steepTransition M)
      (M * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * steepTransition M s * (1 - steepTransition M s)) s := by
  have hA_d : HasDerivAt (fun x ↦ expNegInvGlue (x / M))
      ((s / M)⁻¹ ^ 2 * expNegInvGlue (s / M) * (1 / M)) s := by
    simpa [Function.comp_def] using
      (expNegInvGlue.hasDerivAt (s / M)).comp (x := s) ((hasDerivAt_id s).div_const M)
  have hB_d : HasDerivAt (fun x ↦ expNegInvGlue ((1 - x) / M))
      (((1 - s) / M)⁻¹ ^ 2 * expNegInvGlue ((1 - s) / M) * ((0 - 1) / M)) s := by
    simpa [Function.comp_def] using
      (expNegInvGlue.hasDerivAt ((1 - s) / M)).comp (x := s)
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const M)
  have hq := hA_d.div (hA_d.add hB_d) (steepTransition_den_pos hM).ne'
  dsimp only [Pi.add_apply, Pi.div_apply] at hq
  change HasDerivAt (steepTransition M) _ s at hq
  convert hq using 1
  have hM_ne : M ≠ 0 := hM.ne'; have hs_ne : s ≠ 0 := hs0.ne'
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  have hden_ne : expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M) ≠ 0 :=
    (steepTransition_den_pos hM).ne'
  unfold steepTransition
  field_simp; ring

private lemma steepTransition_strictMonoOn {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (steepTransition M) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (steepTransition_contDiff hM).continuous.continuousOn fun s hs ↦ ?_
  rw [interior_Icc] at hs; rw [(hasDerivAt_steepTransition hM hs.1 hs.2).deriv]
  have hs_pos := hs.1; have h1s_pos := sub_pos.mpr hs.2
  have hu0 := steepTransition_pos_of_pos hM hs_pos
  have hu1 := sub_pos.mpr (steepTransition_lt_one_of_lt_one hM hs.2)
  positivity

private lemma steepTransition_le_two_mul_div {M s : ℝ} (hM : 0 < M)
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) :
    steepTransition M s ≤ 2 * s / M := by
  have h1s : 0 < 1 - s := by linarith
  have hA : expNegInvGlue (s / M) = Real.exp (-M / s) := by
    have heq : -(s / M)⁻¹ = -M / s := by field_simp
    rw [expNegInvGlue, ite_eq_right_iff.mpr fun hle ↦ absurd (div_pos hs0 hM) (not_lt.mpr hle), heq]
  have hB : expNegInvGlue ((1 - s) / M) = Real.exp (-M / (1 - s)) := by
    have heq : -((1 - s) / M)⁻¹ = -M / (1 - s) := by field_simp
    rw [expNegInvGlue, ite_eq_right_iff.mpr fun hle ↦ absurd (div_pos h1s hM) (not_lt.mpr hle), heq]
  have hstep1 : steepTransition M s ≤ Real.exp (-M / s) / Real.exp (-M / (1 - s)) := by
    rw [steepTransition, hA, hB]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _)
      (le_add_of_nonneg_left (Real.exp_nonneg _))
  have hexp_diff : -M / s - -M / (1 - s) ≤ -(M / (2 * s)) := by
    rw [div_sub_div (-M) (-M) hs0.ne' h1s.ne', div_le_iff₀ (by positivity)]
    have hmul : -(M / (2 * s)) * (s * (1 - s)) = -M * (1 - s) / 2 := by field_simp
    have hq : 0 ≤ M * (1 - 3 * s) := mul_nonneg hM.le (by linarith)
    linarith
  have hstep2 : Real.exp (-M / s) / Real.exp (-M / (1 - s)) ≤ Real.exp (-(M / (2 * s))) := by
    rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr hexp_diff
  have hstep3 : Real.exp (-(M / (2 * s))) ≤ 2 * s / M := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    have hlin := Real.add_one_le_exp (M / (2 * s))
    have hinv : (2 * s / M)⁻¹ = M / (2 * s) := by field_simp
    linarith
  exact hstep1.trans (hstep2.trans hstep3)

private lemma exists_steepTransition_eq {M y : ℝ} (hM : 0 < M) (hy0 : 0 < y) (hy1 : y < 1) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, steepTransition M s = y := by
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc zero_le_one
    (steepTransition_contDiff hM).continuous.continuousOn
    ⟨(steepTransition_zero_of_nonpos hM le_rfl).symm ▸ hy0.le,
     (steepTransition_one_of_one_le hM le_rfl).symm ▸ hy1.le⟩
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h0 ↦ ?_, lt_of_le_of_ne hs.2 fun h1 ↦ ?_⟩, hsy⟩
  · rw [← h0, steepTransition_zero_of_nonpos hM le_rfl] at hsy; linarith
  · rw [h1, steepTransition_one_of_one_le hM le_rfl] at hsy; linarith

private lemma exists_steepTransition_knotSeq {M : ℝ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n)
    {y : ℕ → ℝ} (hy0 : y 0 = 0) (hyn : y n = 1) (hy_mono : ∀ j < n, y j < y (j + 1)) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ t n = 1 ∧ (∀ j < n, t j < t (j + 1)) ∧
      ∀ j ≤ n, t j ∈ Set.Icc (0 : ℝ) 1 ∧ steepTransition M (t j) = y j := by
  have hy_nonneg : ∀ j ≤ n, 0 ≤ y j := fun j hj ↦ by
    induction j with
    | zero => simp [hy0]
    | succ a ih => exact (ih (by omega)).trans (hy_mono a (by omega)).le
  have hy_le1 : ∀ j ≤ n, y j ≤ 1 := fun j hj ↦
    hyn ▸ le_of_mono_nat' (fun a ha ↦ (hy_mono a ha).le) hj le_rfl
  have hy_Ioo : ∀ j, 1 ≤ j → j < n → y j ∈ Set.Ioo (0 : ℝ) 1 := fun j hj1 hjn ↦
    ⟨(hy_nonneg (j - 1) (by omega)).trans_lt (by convert hy_mono (j - 1) (by omega) using 2; omega),
     (hy_mono j hjn).trans_le (hy_le1 (j + 1) (by omega))⟩
  let t : ℕ → ℝ := fun j ↦
    if h0 : j = 0 then 0 else if htop : j = n then 1
    else if hlt : 1 ≤ j ∧ j < n then
      Classical.choose (exists_steepTransition_eq hM
        (hy_Ioo j hlt.1 hlt.2).1 (hy_Ioo j hlt.1 hlt.2).2)
    else 1
  have ht_spec : ∀ j ≤ n, t j ∈ Set.Icc (0 : ℝ) 1 ∧ steepTransition M (t j) = y j := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0; simp [t, hy0, steepTransition_zero_of_nonpos hM le_rfl]
    · by_cases htop : j = n
      · subst htop; simp [t, h0, hyn, steepTransition_one_of_one_le hM le_rfl]
      · have hlt : 1 ≤ j ∧ j < n := ⟨by omega, by omega⟩
        have hs := Classical.choose_spec
          (exists_steepTransition_eq hM (hy_Ioo j hlt.1 hlt.2).1 (hy_Ioo j hlt.1 hlt.2).2)
        simp only [t, h0, ↓reduceDIte, htop, hlt, and_self]
        exact ⟨⟨hs.1.1.le, hs.1.2.le⟩, hs.2⟩
  have hn0 : n ≠ 0 := by omega
  refine ⟨t, by simp [t], by simp [t, hn0], fun j hj ↦ ?_, ht_spec⟩
  obtain ⟨hjm, hje⟩ := ht_spec j (by omega); obtain ⟨hj1m, hj1e⟩ := ht_spec (j + 1) (by omega)
  by_contra hle; push Not at hle
  have hule := (steepTransition_strictMonoOn hM).monotoneOn hj1m hjm hle
  rw [hj1e, hje] at hule; linarith [hy_mono j hj]

private lemma cos_mul_pi_ne_zero_of_Ioo {x : ℝ} {m : ℤ}
    (hlo : (2 * m : ℝ) - 1 < 2 * x) (hhi : 2 * x < (2 * m : ℝ) + 1) :
    Real.cos (Real.pi * x) ≠ 0 := by
  intro hc; obtain ⟨l, hl⟩ := Real.cos_eq_zero_iff.mp hc
  have hl_gt : (2 * m - 1 : ℤ) < 2 * l + 1 := by
    have h1 : ((2 * m - 1 : ℤ) : ℝ) * (Real.pi / 2) < (2 * (l : ℝ) + 1) * (Real.pi / 2) := by
      push_cast; nlinarith [Real.pi_pos]
    exact_mod_cast lt_of_mul_lt_mul_right h1 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  have hl_lt : 2 * l + 1 < (2 * m + 1 : ℤ) := by
    have h1 : (2 * (l : ℝ) + 1) * (Real.pi / 2) < ((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
      push_cast; nlinarith [Real.pi_pos]
    exact_mod_cast lt_of_mul_lt_mul_right h1 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  omega

private lemma sin_mul_pi_ne_zero_of_Ioo {x : ℝ} {m : ℤ}
    (hlo : (m : ℝ) < x) (hhi : x < (m : ℝ) + 1) :
    Real.sin (Real.pi * x) ≠ 0 := by
  intro hs; obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.mp hs
  have hl_gt : (m : ℤ) < l := by
    have h1 : (m : ℝ) * Real.pi < (l : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
    exact_mod_cast lt_of_mul_lt_mul_right h1 Real.pi_pos.le
  have hl_lt : l < (m : ℤ) + 1 := by
    have h1 : (l : ℝ) * Real.pi < ((m : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
    exact_mod_cast lt_of_mul_lt_mul_right h1 Real.pi_pos.le
  omega

/-- Smooth compactly supported radial $2k\pi$-twisted Skyrmion ($k \ge 1$), defined via
`rationalPairField` with $P(s) = \sin(k\pi u(s))$ and $Q(s) = \cos(k\pi u(s))$. -/
def evenTwistedSkyrmion (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let M : ℝ := 16 * ((k + 1 : ℕ) : ℝ) ^ 2
  let u : ℝ → ℝ := fun s ↦
    expNegInvGlue (s / M) / (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M))
  rationalPairField (fun s ↦ Real.sin ((k : ℝ) * Real.pi * u s))
    (fun s ↦ Real.cos ((k : ℝ) * Real.pi * u s)) p

/-- Definitional unfolding of `evenTwistedSkyrmion`. -/
theorem evenTwistedSkyrmion_def (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    evenTwistedSkyrmion k p =
      let M : ℝ := 16 * ((k + 1 : ℕ) : ℝ) ^ 2
      let u : ℝ → ℝ := fun s ↦
        expNegInvGlue (s / M) / (expNegInvGlue (s / M) + expNegInvGlue ((1 - s) / M))
      rationalPairField (fun s ↦ Real.sin ((k : ℝ) * Real.pi * u s))
        (fun s ↦ Real.cos ((k : ℝ) * Real.pi * u s)) p := by
  rfl

/-- Canonical smooth compactly supported $2\pi$-Skyrmionium (`main.tex:245, 253`,
``, ``), defined via `rationalPairField` with shifted
phase $\theta(s) = \pi / 4 + (3 \pi / 4) u(s)$ so `smoothSkyrmionium 0 = unitVertical` and
`blochHelicity smoothSkyrmionium 0 = -4 ≠ 0`. -/
def smoothSkyrmionium (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let u : ℝ → ℝ := fun s ↦
    expNegInvGlue (s / 64) / (expNegInvGlue (s / 64) + expNegInvGlue ((1 - s) / 64))
  rationalPairField (fun s ↦ Real.sin (Real.pi / 4 + 3 * Real.pi / 4 * u s))
    (fun s ↦ Real.cos (Real.pi / 4 + 3 * Real.pi / 4 * u s)) p

/-- Definitional unfolding of `smoothSkyrmionium`. -/
theorem smoothSkyrmionium_def (p : EuclideanSpace ℝ (Fin 2)) :
    smoothSkyrmionium p =
      let u : ℝ → ℝ := fun s ↦
        expNegInvGlue (s / 64) / (expNegInvGlue (s / 64) + expNegInvGlue ((1 - s) / 64))
      rationalPairField (fun s ↦ Real.sin (Real.pi / 4 + 3 * Real.pi / 4 * u s))
        (fun s ↦ Real.cos (Real.pi / 4 + 3 * Real.pi / 4 * u s)) p := by
  rfl

private lemma evenTwistedSkyrmion_eq_rationalPair (k : ℕ) :
    evenTwistedSkyrmion k = rationalPairField
      (fun s ↦ Real.sin ((k : ℝ) * Real.pi * steepTransition (16 * ((k + 1 : ℕ) : ℝ) ^ 2) s))
      (fun s ↦ Real.cos ((k : ℝ) * Real.pi * steepTransition (16 * ((k + 1 : ℕ) : ℝ) ^ 2) s)) :=
  rfl

private lemma evenTwistedSkyrmion_den_pos (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    let M : ℝ := 16 * ((k + 1 : ℕ) : ℝ) ^ 2
    0 < Real.cos ((k : ℝ) * Real.pi * steepTransition M s) ^ 2 +
      s * Real.sin ((k : ℝ) * Real.pi * steepTransition M s) ^ 2 := by
  intro M; rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hM : 0 < M := by positivity
    simp [steepTransition_zero_of_nonpos hM le_rfl]
  · by_cases hc : Real.cos ((k : ℝ) * Real.pi * steepTransition M s) = 0
    · have h1 := Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi * steepTransition M s)
      simp only [hc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
      rw [hc, h1]; positivity
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (mul_nonneg hs_pos.le (sq_nonneg _))

private lemma contDiff_evenTwistedSkyrmion (k : ℕ) : ContDiff ℝ ∞ (evenTwistedSkyrmion k) := by
  have hu := steepTransition_contDiff (M := 16 * ((k + 1 : ℕ) : ℝ) ^ 2) (by positivity)
  rw [evenTwistedSkyrmion_eq_rationalPair]; exact contDiff_rationalPairField
    (Real.contDiff_sin.comp (contDiff_const.mul hu))
    (Real.contDiff_cos.comp (contDiff_const.mul hu))
    fun _ hs ↦ (evenTwistedSkyrmion_den_pos k hs).ne'

private lemma evenTwistedSkyrmion_eq_unitVertical_of_ge_one (k : ℕ) {p : Euc2} (hp : 1 ≤ ‖p‖) :
    evenTwistedSkyrmion k p = unitVertical := by
  have hs1 : 1 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    rw [norm_sq_eucl2']; simpa using pow_le_pow_left₀ zero_le_one hp 2
  have hu1 : steepTransition (16 * ((k + 1 : ℕ) : ℝ) ^ 2) (p 0 ^ 2 + p 1 ^ 2) = 1 :=
    steepTransition_one_of_one_le (by positivity) hs1
  have hcos : Real.cos ((k : ℝ) * Real.pi * 1) ^ 2 = 1 := by
    rw [mul_one, Real.cos_nat_mul_pi, ← pow_mul, mul_comm k 2, neg_one_pow_two_mul']
  rw [evenTwistedSkyrmion_eq_rationalPair]
  exact rationalPairField_unitVertical_of_sin_zero (by rw [hu1]; simp [Real.sin_nat_mul_pi])
    (by rw [hu1, hcos])

private lemma radial_bloch_numer_neg {k : ℕ} {M s u : ℝ}
    (hk : 1 ≤ k) (hM_ge : 16 * ((k : ℝ) + 1) ^ 2 ≤ M)
    (hs0 : 0 < s) (hs1 : s < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hu_small : s ≤ 1 / 4 → u ≤ 2 * s / M) :
    -Real.sin ((k : ℝ) * Real.pi * u) * Real.cos ((k : ℝ) * Real.pi * u) ^ 3 -
      s * ((k : ℝ) * Real.pi * (M * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * u * (1 - u))) *
        (Real.cos ((k : ℝ) * Real.pi * u) ^ 2 + s * Real.sin ((k : ℝ) * Real.pi * u) ^ 2) < 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (k : ℝ) * Real.pi * u := ⟨_, rfl⟩
  rw [← hθ]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
  have hpi_gt : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hs_inv : 1 < s * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) := by
    have h1 : s * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) = s⁻¹ + s * (1 - s)⁻¹ ^ 2 := by field_simp
    have h2 : 1 < s⁻¹ := (one_lt_inv₀ hs0).mpr hs1
    have h3 : 0 ≤ s * (1 - s)⁻¹ ^ 2 := by positivity
    linarith
  have hrate : 16 * (k : ℝ) ^ 3 * Real.pi * u * (1 - u) <
      s * ((k : ℝ) * Real.pi * (M * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * u * (1 - u))) := by
    have hpos_f : 0 < (k : ℝ) * Real.pi * (M * u * (1 - u)) :=
      mul_pos (mul_pos hk_pos Real.pi_pos) (mul_pos (mul_pos hM hu0) (sub_pos.mpr hu1))
    have h1 : 16 * (k : ℝ) ^ 3 * Real.pi * u * (1 - u) ≤
        1 * ((k : ℝ) * Real.pi * (M * u * (1 - u))) := by
      have hM_k : 16 * (k : ℝ) ^ 2 ≤ M := by nlinarith
      nlinarith [mul_pos (mul_pos hk_pos Real.pi_pos) (mul_pos hu0 (sub_pos.mpr hu1))]
    have h2 := mul_lt_mul_of_pos_right hs_inv hpos_f
    linarith
  have hsin_bound :
      -Real.sin θ * Real.cos θ ^ 3 ≤ 2 * (k : ℝ) * Real.pi * u * (1 - u) := by
    have hcos_le1 : |Real.cos θ ^ 3| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
    have hcub : -Real.sin θ * Real.cos θ ^ 3 ≤ |Real.sin θ| := by
      calc
        -Real.sin θ * Real.cos θ ^ 3 ≤ |-Real.sin θ * Real.cos θ ^ 3| := le_abs_self _
        _ = |Real.sin θ| * |Real.cos θ ^ 3| := by rw [abs_mul, abs_neg]
        _ ≤ |Real.sin θ| * 1 := mul_le_mul_of_nonneg_left hcos_le1 (abs_nonneg _)
        _ = |Real.sin θ| := mul_one _
    by_cases hu_half : u ≤ 1 / 2
    · have hsin_le : |Real.sin θ| ≤ (k : ℝ) * Real.pi * u := by
        simpa [hθ, abs_of_pos (mul_pos (mul_pos hk_pos Real.pi_pos) hu0)] using
          Real.abs_sin_le_abs (x := θ)
      nlinarith [mul_pos (mul_pos hk_pos Real.pi_pos) hu0]
    · push Not at hu_half
      have harg : (k : ℝ) * Real.pi * (1 - u) = (k : ℝ) * Real.pi - θ := by rw [hθ]; ring
      have hsin_le : |Real.sin θ| ≤ (k : ℝ) * Real.pi * (1 - u) := by
        have hsin_eq : |Real.sin θ| = |Real.sin ((k : ℝ) * Real.pi - θ)| := by
          rw [Real.sin_nat_mul_pi_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul]
        rw [hsin_eq, ← harg]
        simpa [abs_of_pos (mul_pos (mul_pos hk_pos Real.pi_pos) (sub_pos.mpr hu1))] using
          Real.abs_sin_le_abs (x := (k : ℝ) * Real.pi * (1 - u))
      nlinarith [mul_pos (mul_pos hk_pos Real.pi_pos) (sub_pos.mpr hu1)]
  have hD_ge : 1 / 4 ≤ Real.cos θ ^ 2 + s * Real.sin θ ^ 2 := by
    by_cases hs_q : 1 / 4 ≤ s
    · nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
    · push Not at hs_q
      have hku : (k : ℝ) * u < 1 / 4 := by
        have h1 : (k : ℝ) * (2 * s / M) < 1 / 4 := by
          rw [← mul_div_assoc, div_lt_iff₀ hM]; nlinarith
        exact (mul_le_mul_of_nonneg_left (hu_small hs_q.le) hk_pos.le).trans_lt h1
      have hθ_lt : θ < Real.pi / 4 := by rw [hθ]; nlinarith [Real.pi_pos]
      have hcos_gt : 1 / 2 < Real.cos θ := by
        have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
          (hθ ▸ mul_nonneg (mul_nonneg hk_pos.le Real.pi_pos.le) hu0.le) (by linarith) hθ_lt
        have h2 : 1 / 2 < Real.sqrt 2 / 2 := by
          rw [lt_div_iff₀ (by norm_num), one_div_mul_cancel (by norm_num)]
          exact Real.lt_sqrt_of_sq_lt (by norm_num)
        linarith [Real.cos_pi_div_four]
      nlinarith [mul_nonneg hs0.le (sq_nonneg (Real.sin θ))]
  set R := s * ((k : ℝ) * Real.pi * (M * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * u * (1 - u)))
  have hk_pow : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hR_gt : 8 * (k : ℝ) * Real.pi * u * (1 - u) < R := by
    have h1 : 8 * (k : ℝ) * Real.pi * u * (1 - u) ≤
        16 * (k : ℝ) ^ 3 * Real.pi * u * (1 - u) := by
      have hp : 0 ≤ (k : ℝ) * Real.pi * u * (1 - u) := by
        exact mul_nonneg (mul_nonneg (mul_nonneg hk_pos.le Real.pi_pos.le) hu0.le)
          (sub_pos.mpr hu1).le
      nlinarith
    exact h1.trans_lt hrate
  have hR_prod : 2 * (k : ℝ) * Real.pi * u * (1 - u) < R * (1 / 4) := by linarith
  have hD_prod : R * (1 / 4) ≤ R * (Real.cos θ ^ 2 + s * Real.sin θ ^ 2) := by
    exact mul_le_mul_of_nonneg_left hD_ge (by positivity)
  linarith

private lemma blochHelicity_evenTwistedSkyrmion_neg {k : ℕ} (hk : 1 ≤ k) {p : Euc2}
    (hp0 : p ≠ 0) (hp1 : ‖p‖ < 1) :
    EuclideanSpace.blochHelicity (evenTwistedSkyrmion k) p < 0 := by
  let M : ℝ := 16 * ((k + 1 : ℕ) : ℝ) ^ 2
  have hM : 0 < M := by positivity
  let s := p 0 ^ 2 + p 1 ^ 2
  have hs0 : 0 < s := by
    dsimp only [s]; rw [norm_sq_eucl2']; exact sq_pos_of_pos (norm_pos_iff.mpr hp0)
  have hs1 : s < 1 := by dsimp only [s]; rw [norm_sq_eucl2']; nlinarith [norm_nonneg p]
  have h1 := (hasDerivAt_steepTransition hM hs0 hs1).const_mul ((k : ℝ) * Real.pi)
  have hD_pos := evenTwistedSkyrmion_den_pos k hs0.le
  rw [evenTwistedSkyrmion_eq_rationalPair,
    blochHelicity_rationalPairField h1.sin.differentiableAt h1.cos.differentiableAt hD_pos.ne',
    h1.sin.deriv, h1.cos.deriv]
  set u := steepTransition M s; set θ := (k : ℝ) * Real.pi * u
  set D := Real.cos θ ^ 2 + s * Real.sin θ ^ 2
  have hnum_eq : -4 * Real.sin θ * Real.cos θ ^ 3 +
      4 * s * (Real.sin θ * (-Real.sin θ * ((k : ℝ) * Real.pi *
        (M * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * u * (1 - u)))) -
        Real.cos θ * ((k : ℝ) * Real.pi *
        (M * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * u * (1 - u))) * Real.cos θ) * D =
      4 * (-Real.sin θ * Real.cos θ ^ 3 -
        s * ((k : ℝ) * Real.pi * (M * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * u * (1 - u))) * D) := by
    linear_combination -4 * s * ((k : ℝ) * Real.pi *
      (M * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * u * (1 - u))) * D * Real.sin_sq_add_cos_sq θ
  change (-4 * Real.sin θ * Real.cos θ ^ 3 + _) / D ^ 2 < 0
  rw [hnum_eq]; refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hD_pos)
  have hneg := radial_bloch_numer_neg hk (by simp [M]) hs0 hs1
    (steepTransition_pos_of_pos hM hs0) (steepTransition_lt_one_of_lt_one hM hs1)
    (steepTransition_le_two_mul_div hM hs0)
  linarith

private noncomputable def skyrmioniumPhase (s : ℝ) : ℝ :=
  Real.pi / 4 + 3 * Real.pi / 4 * steepTransition 64 s

private lemma smoothSkyrmionium_eq_rationalPair :
    smoothSkyrmionium =
      rationalPairField (fun s ↦ Real.sin (skyrmioniumPhase s))
        (fun s ↦ Real.cos (skyrmioniumPhase s)) :=
  rfl

private lemma smoothSkyrmionium_den_pos {s : ℝ} (hs : 0 ≤ s) :
    0 < Real.cos (skyrmioniumPhase s) ^ 2 + s * Real.sin (skyrmioniumPhase s) ^ 2 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [skyrmioniumPhase, steepTransition_zero_of_nonpos (by norm_num) le_rfl]
    simp only [mul_zero, add_zero, zero_mul, Real.cos_pi_div_four]
    positivity
  · by_cases hc : Real.cos (skyrmioniumPhase s) = 0
    · have h1 := Real.sin_sq_add_cos_sq (skyrmioniumPhase s)
      simp only [hc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
      rw [hc, h1]; positivity
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (mul_nonneg hs_pos.le (sq_nonneg _))

private lemma contDiff_smoothSkyrmionium : ContDiff ℝ ∞ smoothSkyrmionium := by
  have hu := steepTransition_contDiff (M := 64) (by norm_num)
  have hθ : ContDiff ℝ ∞ skyrmioniumPhase := contDiff_const.add (contDiff_const.mul hu)
  rw [smoothSkyrmionium_eq_rationalPair]
  exact contDiff_rationalPairField (Real.contDiff_sin.comp hθ) (Real.contDiff_cos.comp hθ)
    fun _ hs ↦ (smoothSkyrmionium_den_pos hs).ne'

private lemma smoothSkyrmionium_eq_unitVertical_of_ge_one {p : Euc2} (hp : 1 ≤ ‖p‖) :
    smoothSkyrmionium p = unitVertical := by
  have hs1 : 1 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    rw [norm_sq_eucl2']; simpa using pow_le_pow_left₀ zero_le_one hp 2
  have hθ : skyrmioniumPhase (p 0 ^ 2 + p 1 ^ 2) = Real.pi := by
    dsimp only [skyrmioniumPhase]; rw [steepTransition_one_of_one_le (by norm_num) hs1]; ring
  rw [smoothSkyrmionium_eq_rationalPair]
  exact rationalPairField_unitVertical_of_sin_zero (by rw [hθ, Real.sin_pi])
    (by rw [hθ, Real.cos_pi]; norm_num)

private lemma blochHelicity_smoothSkyrmionium_neg {p : Euc2} (hp1 : ‖p‖ < 1) :
    EuclideanSpace.blochHelicity smoothSkyrmionium p < 0 := by
  have hM : (0 : ℝ) < 64 := by norm_num
  rcases eq_or_ne p 0 with rfl | hp0
  · have hθ : DifferentiableAt ℝ skyrmioniumPhase 0 :=
      ((contDiff_const.add (contDiff_const.mul
        (steepTransition_contDiff hM))).differentiable (by simp)).differentiableAt
    have hs0 : (0 : Euc2) 0 ^ 2 + (0 : Euc2) 1 ^ 2 = 0 := by simp
    rw [smoothSkyrmionium_eq_rationalPair, blochHelicity_rationalPairField
      (hs0 ▸ hθ.sin) (hs0 ▸ hθ.cos) (hs0 ▸ (smoothSkyrmionium_den_pos le_rfl).ne'), hs0]
    have hθ0 : skyrmioniumPhase 0 = Real.pi / 4 := by
      dsimp only [skyrmioniumPhase]; rw [steepTransition_zero_of_nonpos hM le_rfl]; ring
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hθ0, Real.sin_pi_div_four, Real.cos_pi_div_four, mul_zero, zero_mul, zero_mul, add_zero,
      zero_mul, add_zero, show (-4 * (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ^ 3) =
        -4 * ((Real.sqrt 2 / 2) ^ 2) ^ 2 by ring, hsq]
    norm_num
  · set s := p 0 ^ 2 + p 1 ^ 2
    have hs0 : 0 < s := by
      dsimp only [s]; rw [norm_sq_eucl2']; exact sq_pos_of_pos (norm_pos_iff.mpr hp0)
    have hs1 : s < 1 := by dsimp only [s]; rw [norm_sq_eucl2']; nlinarith [norm_nonneg p]
    have h1 : HasDerivAt skyrmioniumPhase
        (3 * Real.pi / 4 * (64 * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) *
          steepTransition 64 s * (1 - steepTransition 64 s))) s :=
      ((hasDerivAt_steepTransition hM hs0 hs1).const_mul (3 * Real.pi / 4)).const_add
        (Real.pi / 4)
    have hD_pos := smoothSkyrmionium_den_pos hs0.le
    rw [smoothSkyrmionium_eq_rationalPair, blochHelicity_rationalPairField
      h1.sin.differentiableAt h1.cos.differentiableAt hD_pos.ne', h1.sin.deriv, h1.cos.deriv]
    set u := steepTransition 64 s; set θ := skyrmioniumPhase s
    set du := 3 * Real.pi / 4 * (64 * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) * u * (1 - u))
    set D := Real.cos θ ^ 2 + s * Real.sin θ ^ 2
    have hnum_eq : -4 * Real.sin θ * Real.cos θ ^ 3 +
        4 * s * (Real.sin θ * (-Real.sin θ * du) - Real.cos θ * du * Real.cos θ) * D =
        4 * (-Real.sin θ * Real.cos θ ^ 3 - s * du * D) := by
      linear_combination -4 * s * du * D * Real.sin_sq_add_cos_sq θ
    change (-4 * Real.sin θ * Real.cos θ ^ 3 + _) / D ^ 2 < 0
    rw [hnum_eq]; refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hD_pos)
    have hu0 : 0 < u := steepTransition_pos_of_pos hM hs0
    have hu1 : u < 1 := steepTransition_lt_one_of_lt_one hM hs1
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    suffices -Real.sin θ * Real.cos θ ^ 3 - s * du * D < 0 by linarith
    by_cases hu_le : u ≤ 1 / 3
    · have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
        (by dsimp only [θ, skyrmioniumPhase]; nlinarith [Real.pi_pos])
        (by dsimp only [θ, skyrmioniumPhase]; nlinarith [Real.pi_pos])
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp only [θ, skyrmioniumPhase]; nlinarith [Real.pi_pos],
         by dsimp only [θ, skyrmioniumPhase]; nlinarith [Real.pi_pos]⟩
      have hdu_pos : 0 < s * du * D := by positivity
      nlinarith [mul_nonneg hsin_nn (pow_nonneg hcos_nn 3)]
    · push Not at hu_le
      have hs_gt : 1 / 4 < s := by
        by_contra hs_le; push Not at hs_le
        linarith [steepTransition_le_two_mul_div hM hs0 hs_le]
      have hD_ge : 1 / 4 ≤ D := by
        dsimp only [D]
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
      have hs_inv : 1 < s * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) := by
        have h_eq : s * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2) = s⁻¹ + s * (1 - s)⁻¹ ^ 2 := by field_simp
        linarith [(one_lt_inv₀ hs0).mpr hs1, show 0 ≤ s * (1 - s)⁻¹ ^ 2 by positivity]
      have hdu_eq : s * du = (s * (s⁻¹ ^ 2 + (1 - s)⁻¹ ^ 2)) * (48 * Real.pi * u * (1 - u)) := by
        dsimp only [du]; ring
      have hpu : 0 < Real.pi * (1 - u) := mul_pos Real.pi_pos h1u
      have hsdu : 16 * Real.pi * (1 - u) < s * du := by
        rw [hdu_eq]
        have hc : 16 * Real.pi * (1 - u) < 48 * Real.pi * u * (1 - u) := by
          nlinarith only [hu_le, hpu]
        exact hc.trans ((lt_mul_iff_one_lt_left (by positivity)).mpr hs_inv)
      have hrate : 4 * Real.pi * (1 - u) < s * du * D := by
        have h1 : (s * du) * (1 / 4) ≤ (s * du) * D :=
          mul_le_mul_of_nonneg_left hD_ge (by positivity)
        linarith only [hsdu, h1]
      have hcub : -Real.sin θ * Real.cos θ ^ 3 ≤ |Real.sin θ| := by
        calc -Real.sin θ * Real.cos θ ^ 3 ≤ |-Real.sin θ * Real.cos θ ^ 3| := le_abs_self _
          _ = |Real.sin θ| * |Real.cos θ| ^ 3 := by rw [abs_mul, abs_neg, abs_pow]
          _ ≤ |Real.sin θ| * 1 ^ 3 := by gcongr; exact Real.abs_cos_le_one θ
          _ = |Real.sin θ| := by ring
      have hsin_le : |Real.sin θ| ≤ 3 * Real.pi / 4 * (1 - u) := by
        rw [← Real.sin_pi_sub θ, show Real.pi - θ = 3 * Real.pi / 4 * (1 - u) by
          dsimp only [θ, skyrmioniumPhase]; ring]
        simpa [abs_of_pos (by positivity : 0 < 3 * Real.pi / 4 * (1 - u))] using
          Real.abs_sin_le_abs (x := 3 * Real.pi / 4 * (1 - u))
      have hgap : 3 * Real.pi / 4 * (1 - u) < 4 * Real.pi * (1 - u) := by
        nlinarith only [Real.pi_pos, h1u]
      linarith only [hrate, hcub, hsin_le, hgap]

/-- **Concrete smooth compactly supported $2\pi$-Skyrmionium witness**: `smoothSkyrmionium`
satisfies all axioms of `IsIsolatedChiralSkyrmion` on ambient disc `Metric.ball 0 2` with
unpunctured chiral core `Metric.ball 0 1` (`smoothSkyrmionium 0 = unitVertical`,
`smoothSkyrmionium p = unitVertical` outside `Metric.ball 0 1`, and strictly negative Bloch
helicity density on all of `Metric.ball 0 1`). -/
theorem isIsolatedChiralSkyrmion_smoothSkyrmionium :
    IsIsolatedChiralSkyrmion
      (TopologicalSpace.Opens.mk (Metric.ball 0 2) Metric.isOpen_ball)
      (TopologicalSpace.Opens.mk (Metric.ball 0 1) Metric.isOpen_ball)
      smoothSkyrmionium := by
  rw [isIsolatedChiralSkyrmion_iff]
  refine ⟨?_, ?_, contDiff_smoothSkyrmionium.contDiffOn,
    fun p _ ↦ norm_rationalPairField_eq_one (fun _ hs ↦ (smoothSkyrmionium_den_pos hs).ne') p,
    ?_, ?_⟩
  · exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  · exact (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  · intro p hp
    rw [TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right] at hp
    exact (blochHelicity_smoothSkyrmionium_neg hp).ne
  · intro p _ hpS
    rw [TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right, not_lt] at hpS
    exact smoothSkyrmionium_eq_unitVertical_of_ge_one hpS

private lemma evenTwistedSkyrmion_nested_charges {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℕ → ℝ, 0 < r 1 ∧ (∀ j, 1 ≤ j → j < k + k → r j < r (j + 1)) ∧ r (k + k) < 1 ∧
      (∀ j, 1 ≤ j → j ≤ k + k → ∀ p ∈ Metric.sphere (0 : Euc2) (r j),
        evenTwistedSkyrmion k p 2 = 0) ∧
      skyrmionCharge (Metric.closedBall 0 (r 1)) (evenTwistedSkyrmion k) =
        -((-1 : ℝ) ^ (k + k - 1)) / 2 ∧
      (∀ j, 1 ≤ j → j < k + k →
        skyrmionCharge {p | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)}
          (evenTwistedSkyrmion k) = 0) ∧
      skyrmionCharge {p | r (k + k) ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1} (evenTwistedSkyrmion k) = -1 / 2 ∧
      skyrmionCharge (Metric.closedBall 0 1) (evenTwistedSkyrmion k) =
        -(1 + (-1 : ℝ) ^ (k + k - 1)) / 2 := by
  obtain ⟨M, hM, hM_eq⟩ : ∃ M : ℝ, 0 < M ∧ M = 16 * ((k + 1 : ℕ) : ℝ) ^ 2 := ⟨_, by positivity, rfl⟩
  let u : ℝ → ℝ := steepTransition M
  let P : ℝ → ℝ := fun s ↦ Real.sin ((k : ℝ) * Real.pi * u s)
  let Q : ℝ → ℝ := fun s ↦ Real.cos ((k : ℝ) * Real.pi * u s)
  have hv_eq : evenTwistedSkyrmion k = rationalPairField P Q := by
    rw [evenTwistedSkyrmion_eq_rationalPair]; simp only [P, Q, u, hM_eq]
  have hD_ne : ∀ s ≥ 0, Q s ^ 2 + s * P s ^ 2 ≠ 0 := fun s hs ↦ by
    have h := (evenTwistedSkyrmion_den_pos k hs).ne'
    change Real.cos ((k : ℝ) * Real.pi * steepTransition (16 * ↑(k + 1) ^ 2) s) ^ 2 +
      s * Real.sin ((k : ℝ) * Real.pi * steepTransition (16 * ↑(k + 1) ^ 2) s) ^ 2 ≠ 0 at h
    rwa [← hM_eq] at h
  let g : ℝ → ℝ := fun s ↦ Q s ^ 2 - s * P s ^ 2
  have hn : 1 ≤ k + k := by omega
  obtain ⟨t, ht0, htn, ht_mono, ht_spec⟩ := exists_steepTransition_knotSeq hM hn
    (y := fun j ↦ (j : ℝ) / ((k + k : ℕ) : ℝ)) (by simp)
    (div_self (by positivity : ((k + k : ℕ) : ℝ) ≠ 0))
    (fun j _ ↦ div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self j) (by positivity))
  have ht_pos : ∀ j, 1 ≤ j → j ≤ k + k → 0 < t j :=
    fun j hj1 hjn ↦ pos_of_strictMono_nat' (by rw [ht0]) ht_mono hj1 hjn
  have hg_even : ∀ m, m ≤ k → g (t (2 * m)) = 1 := by
    intro m hm; have harg : (k : ℝ) * Real.pi * u (t (2 * m)) = (m : ℝ) * Real.pi := by
      dsimp only [u]; rw [(ht_spec (2 * m) (by omega)).2]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hcos_sq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm m 2, neg_one_pow_two_mul']
    simp [g, P, Q, harg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, hcos_sq]
  have hg_odd : ∀ m, m < k → g (t (2 * m + 1)) < 0 := by
    intro m hm; have harg : (k : ℝ) * Real.pi * u (t (2 * m + 1)) =
        ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
      dsimp only [u]; rw [(ht_spec (2 * m + 1) (by omega)).2]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hcos0 : Real.cos (((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 :=
      Real.cos_eq_zero_iff.mpr ⟨m, by push_cast; ring⟩
    have hsc := Real.sin_sq_add_cos_sq (((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2))
    simp only [hcos0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsc
    dsimp only [g, P, Q]; rw [harg, hcos0, hsc]; linarith [ht_pos (2 * m + 1) (by omega) (by omega)]
  obtain ⟨r, hr1, hr_mono, hrn, hr_root⟩ := exists_root_radii_of_alternating hn ht0 htn ht_mono
    (by
      have hu_cont : Continuous u := (steepTransition_contDiff hM).continuous
      have hP_cont : Continuous P := Real.continuous_sin.comp (continuous_const.mul hu_cont)
      have hQ_cont : Continuous Q := Real.continuous_cos.comp (continuous_const.mul hu_cont)
      exact (hQ_cont.pow 2).sub (continuous_id.mul (hP_cont.pow 2)))
    fun j hj1 hjk ↦ by
      dsimp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, id_eq]
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm1 : 1 ≤ m := by omega
        have h1 : Q (t (m + m - 1)) ^ 2 - t (m + m - 1) * P (t (m + m - 1)) ^ 2 < 0 := by
          rw [show m + m - 1 = 2 * (m - 1) + 1 by omega]; exact hg_odd (m - 1) (by omega)
        have h2 : Q (t (m + m)) ^ 2 - t (m + m) * P (t (m + m)) ^ 2 = 1 := by
          rw [show m + m = 2 * m by omega]; exact hg_even m (by omega)
        exact Or.inl ⟨h1, by linarith⟩
      · have h1 :
            Q (t (2 * m + 1 - 1)) ^ 2 - t (2 * m + 1 - 1) * P (t (2 * m + 1 - 1)) ^ 2 = 1 := by
          rw [show 2 * m + 1 - 1 = 2 * m by omega]; exact hg_even m (by omega)
        have h2 := hg_odd m (by omega)
        dsimp only [g] at h2
        exact Or.inr ⟨by linarith, h2⟩
  have hr_pos : ∀ j, 1 ≤ j → j ≤ k + k → 0 < r j := by
    intro j hj1 hjk; induction j, hj1 using Nat.le_induction with
    | base => exact hr1 | succ m hm ih => exact (ih (by omega)).trans (hr_mono m hm hjk)
  have heq : ∀ j, 1 ≤ j → j ≤ k + k →
      ∀ p ∈ Metric.sphere (0 : Euc2) (r j), evenTwistedSkyrmion k p 2 = 0 := by
    intro j hj1 hjk p hp; rw [Metric.mem_sphere, dist_zero_right] at hp
    have hs_p : p 0 ^ 2 + p 1 ^ 2 = r j ^ 2 := by rw [norm_sq_eucl2', hp]
    have hgj : g (r j ^ 2) = 0 := (hr_root j hj1 hjk).2
    dsimp only [g] at hgj
    rw [hv_eq, rationalPairField_apply_two, hs_p, hgj, zero_div]
  have hw : ∀ j, 1 ≤ j → j ≤ k + k →
      equatorialWindingNumber (evenTwistedSkyrmion k) 0 (r j) = (1 : ℤ) := fun j hj1 hjk ↦ by
    rw [hv_eq]
    exact rationalPairField_sincos_winding_one (hr_pos j hj1 hjk) (hr_root j hj1 hjk).2
  have hu_mono := steepTransition_strictMonoOn hM
  have hp_disc : ∀ p ∈ Metric.closedBall (0 : Euc2) (r 1),
      1 + ((-1 : ℝ) ^ (k + k) * 1) * evenTwistedSkyrmion k p 2 ≠ 0 := by
    intro p hp; rw [Metric.mem_closedBall, dist_zero_right] at hp
    have hs_le : p 0 ^ 2 + p 1 ^ 2 ≤ r 1 ^ 2 := by
      rw [norm_sq_eucl2']; exact pow_le_pow_left₀ (norm_nonneg p) hp 2
    have hsp_mem : p 0 ^ 2 + p 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (hs_le.trans_lt (hr_root 1 le_rfl hn).1.2).le.trans (ht_spec 1 hn).1.2⟩
    have hu_lt := hu_mono hsp_mem (ht_spec 1 hn).1 (hs_le.trans_lt (hr_root 1 le_rfl hn).1.2)
    rw [(ht_spec 1 hn).2, lt_div_iff₀ (by positivity)] at hu_lt
    have hu_nn : 0 ≤ u (p 0 ^ 2 + p 1 ^ 2) := by
      rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2) with hs0 | hs_pos
      · simp [u, ← hs0, steepTransition_zero_of_nonpos hM le_rfl]
      · exact (steepTransition_pos_of_pos hM hs_pos).le
    have hcos_ne : Q (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := by
      dsimp only [Q]; rw [show (k : ℝ) * Real.pi * u (p 0 ^ 2 + p 1 ^ 2) =
        Real.pi * ((k : ℝ) * u (p 0 ^ 2 + p 1 ^ 2)) by ring]
      have hu_lt' : (k : ℝ) * u (p 0 ^ 2 + p 1 ^ 2) < 1 / 2 := by
        dsimp only [u]; push_cast at hu_lt; linarith
      have hu_nn' : (0 : ℝ) ≤ (k : ℝ) * u (p 0 ^ 2 + p 1 ^ 2) :=
        mul_nonneg (by positivity) hu_nn
      exact cos_mul_pi_ne_zero_of_Ioo (m := 0) (by push_cast; linarith) (by push_cast; linarith)
    rw [mul_one, ← two_mul, neg_one_pow_two_mul', hv_eq, rationalPairField_apply_two]
    exact (rationalPairField_pole_avoidance (hD_ne _ (by positivity))).1 hcos_ne
  have hp_inner : ∀ j, 1 ≤ j → j < k + k →
      ∀ p ∈ {p : Euc2 | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)},
        1 + ((-1 : ℝ) ^ (k + k - j) * 1) * evenTwistedSkyrmion k p 2 ≠ 0 := by
    intro j hj1 hjk p hp; simp only [Set.mem_ofPred_eq, sub_zero] at hp
    have hs_ge : r j ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
      rw [norm_sq_eucl2']; exact pow_le_pow_left₀ (hr_pos j hj1 (by omega)).le hp.1 2
    have hs_le : p 0 ^ 2 + p 1 ^ 2 ≤ r (j + 1) ^ 2 := by
      rw [norm_sq_eucl2']; exact pow_le_pow_left₀ (norm_nonneg p) hp.2 2
    have hsp_mem : p 0 ^ 2 + p 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity,
       (hs_le.trans_lt (hr_root (j + 1) (by omega) hjk).1.2).le.trans
         (ht_spec (j + 1) (by omega)).1.2⟩
    have hu_gt := hu_mono (ht_spec (j - 1) (by omega)).1 hsp_mem
      ((hr_root j hj1 (by omega)).1.1.trans_le hs_ge)
    have hu_lt := hu_mono hsp_mem (ht_spec (j + 1) (by omega)).1
      (hs_le.trans_lt (hr_root (j + 1) (by omega) hjk).1.2)
    rw [(ht_spec (j - 1) (by omega)).2, div_lt_iff₀ (by positivity)] at hu_gt
    rw [(ht_spec (j + 1) (by omega)).2, lt_div_iff₀ (by positivity)] at hu_lt
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      rw [Nat.cast_sub (by omega : 1 ≤ m + m)] at hu_gt
      push_cast at hu_gt hu_lt
      have hcos_ne : Q (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := by
        dsimp only [Q]; rw [show (k : ℝ) * Real.pi * u (p 0 ^ 2 + p 1 ^ 2) =
          Real.pi * ((k : ℝ) * u (p 0 ^ 2 + p 1 ^ 2)) by ring]
        exact cos_mul_pi_ne_zero_of_Ioo (m := m)
          (by dsimp only [u]; push_cast; linarith) (by dsimp only [u]; push_cast; linarith)
      rw [(show k + k - (m + m) = 2 * (k - m) by omega), mul_one, neg_one_pow_two_mul',
        hv_eq, rationalPairField_apply_two]
      exact (rationalPairField_pole_avoidance (hD_ne _ (by positivity))).1 hcos_ne
    · rw [(show 2 * m + 1 - 1 = 2 * m by omega)] at hu_gt
      push_cast at hu_gt hu_lt
      have hsin_ne : P (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := by
        dsimp only [P]; rw [show (k : ℝ) * Real.pi * u (p 0 ^ 2 + p 1 ^ 2) =
          Real.pi * ((k : ℝ) * u (p 0 ^ 2 + p 1 ^ 2)) by ring]
        exact sin_mul_pi_ne_zero_of_Ioo (m := m)
          (by dsimp only [u]; push_cast; linarith) (by dsimp only [u]; push_cast; linarith)
      rw [(show k + k - (2 * m + 1) = 2 * (k - m - 1) + 1 by omega), mul_one,
        neg_one_pow_two_mul_add_one', hv_eq, rationalPairField_apply_two]
      exact (rationalPairField_pole_avoidance (hD_ne _ (by positivity))).2
        ((sq_pos_of_pos (hr_pos (2 * m + 1) (by omega) (by omega))).trans_le hs_ge) hsin_ne
  have hp_outer : ∀ p ∈ {p : Euc2 | r (k + k) ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1},
      1 + (1 : ℝ) * evenTwistedSkyrmion k p 2 ≠ 0 := by
    intro p hp; simp only [Set.mem_ofPred_eq, sub_zero] at hp
    have hs_ge : r (k + k) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
      rw [norm_sq_eucl2']; exact pow_le_pow_left₀ (hr_pos (k + k) (by omega) le_rfl).le hp.1 2
    have hs_le : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
      rw [norm_sq_eucl2']; simpa using pow_le_pow_left₀ (norm_nonneg p) hp.2 2
    have hsp_mem : p 0 ^ 2 + p 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hs_le⟩
    have hu_gt := hu_mono (ht_spec (k + k - 1) (by omega)).1 hsp_mem
      ((hr_root (k + k) (by omega) le_rfl).1.1.trans_le hs_ge)
    rw [(ht_spec (k + k - 1) (by omega)).2, div_lt_iff₀ (by positivity),
      Nat.cast_sub (by omega : 1 ≤ k + k)] at hu_gt
    push_cast at hu_gt
    have hu_le : steepTransition M (p 0 ^ 2 + p 1 ^ 2) ≤ 1 := by
      simpa [steepTransition_one_of_one_le hM le_rfl] using
        hu_mono.monotoneOn hsp_mem ⟨zero_le_one, le_rfl⟩ hs_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hcos_ne : Q (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := by
      dsimp only [Q, u]; rw [show (k : ℝ) * Real.pi * steepTransition M (p 0 ^ 2 + p 1 ^ 2) =
        Real.pi * ((k : ℝ) * steepTransition M (p 0 ^ 2 + p 1 ^ 2)) by ring]
      exact cos_mul_pi_ne_zero_of_Ioo (m := k) (by push_cast; linarith)
        (by push_cast; nlinarith)
    rw [hv_eq, rationalPairField_apply_two]
    exact (rationalPairField_pole_avoidance (hD_ne _ (by positivity))).1 hcos_ne
  exact ⟨r, hr1, hr_mono, hrn, heq, nested_charges_of_radial_eq_winding hn hr1 hr_mono hrn
    (contDiff_evenTwistedSkyrmion k)
    (fun p ↦ norm_rationalPairField_eq_one (fun _ hs ↦ (evenTwistedSkyrmion_den_pos k hs).ne') p)
    heq hw (fun p hp ↦ evenTwistedSkyrmion_eq_unitVertical_of_ge_one k
      (by rw [Metric.mem_sphere, dist_zero_right] at hp; exact hp.ge)) hp_disc hp_inner hp_outer⟩

private noncomputable def oddTwistedSkyrmion (k : ℕ) (p : Euc2) : Euc3 :=
  let M : ℝ := 16 * ((k + 1 : ℕ) : ℝ) ^ 2
  stereographicBlochField
    (fun s ↦ ((8 * k + 1 : ℕ) : ℝ) * (1 - steepTransition M s) *
      Real.cos ((k : ℝ) * Real.pi * steepTransition M s)) p

private noncomputable def oddKnotY (k j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 2 * k + 1 then 1
  else if j = 2 * k then (4 * (k : ℝ) - 1) / (4 * (k : ℝ)) else (j : ℝ) / (2 * (k : ℝ))

private lemma oddKnotY_zero (k : ℕ) : oddKnotY k 0 = 0 := by simp [oddKnotY]

private lemma oddKnotY_top (k : ℕ) : oddKnotY k (2 * k + 1) = 1 := by simp [oddKnotY]

private lemma oddKnotY_two_mul_self {k : ℕ} (hk : 1 ≤ k) :
    oddKnotY k (2 * k) = (4 * (k : ℝ) - 1) / (4 * (k : ℝ)) := by
  have h1 : 2 * k ≠ 0 := by omega
  simp [oddKnotY, h1]

private lemma oddKnotY_of_lt {k j : ℕ} (hj0 : 1 ≤ j) (hj : j < 2 * k) :
    oddKnotY k j = (j : ℝ) / (2 * (k : ℝ)) := by
  have h1 : j ≠ 0 := by omega
  have h2 : j ≠ 2 * k + 1 := by omega
  have h3 : j ≠ 2 * k := by omega
  simp [oddKnotY, h1, h2, h3]

private lemma oddKnotY_strictMono {k j : ℕ} (hj : j < 2 * k + 1) :
    oddKnotY k j < oddKnotY k (j + 1) := by
  by_cases hk0 : k = 0
  · subst hk0; have hj0 : j = 0 := by omega
    rw [hj0, oddKnotY_zero, show (0 : ℕ) + 1 = 2 * 0 + 1 by omega, oddKnotY_top]; norm_num
  · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
    · rw [oddKnotY_zero]
      rcases eq_or_lt_of_le (by omega : 1 ≤ k) with h1 | hk2
      · rw [← h1]; simp [oddKnotY]
      · rw [oddKnotY_of_lt le_rfl (by omega)]; positivity
    · rcases eq_or_lt_of_le (by omega : j + 1 ≤ 2 * k + 1) with htop | hlt_top
      · have hj2k : j = 2 * k := by omega
        rw [htop, oddKnotY_top, hj2k, oddKnotY_two_mul_self (by omega), div_lt_one (by linarith)]
        linarith
      · rcases eq_or_lt_of_le (by omega : j + 1 ≤ 2 * k) with h2k | hlt2k
        · have hj_prev : j = 2 * k - 1 := by omega
          rw [h2k, oddKnotY_two_mul_self (by omega), oddKnotY_of_lt hj0 (by omega),
            div_lt_div_iff₀ (by linarith) (by linarith), hj_prev,
            Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; nlinarith
        · rw [oddKnotY_of_lt hj0 (by omega), oddKnotY_of_lt (by omega) hlt2k,
            div_lt_div_iff₀ (by linarith) (by linarith)]; push_cast; nlinarith

private lemma oddTwistedSkyrmion_nested_charges (k : ℕ) :
    ∃ r : ℕ → ℝ, 0 < r 1 ∧ (∀ j, 1 ≤ j → j < 2 * k + 1 → r j < r (j + 1)) ∧
      r (2 * k + 1) < 1 ∧
      (∀ j, 1 ≤ j → j ≤ 2 * k + 1 → ∀ p ∈ Metric.sphere (0 : Euc2) (r j),
        oddTwistedSkyrmion k p 2 = 0) ∧
      skyrmionCharge (Metric.closedBall 0 (r 1)) (oddTwistedSkyrmion k) =
        -((-1 : ℝ) ^ (2 * k + 1 - 1)) / 2 ∧
      (∀ j, 1 ≤ j → j < 2 * k + 1 →
        skyrmionCharge {p | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)}
          (oddTwistedSkyrmion k) = 0) ∧
      skyrmionCharge {p | r (2 * k + 1) ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1}
        (oddTwistedSkyrmion k) = -1 / 2 ∧
      skyrmionCharge (Metric.closedBall 0 1) (oddTwistedSkyrmion k) =
        -(1 + (-1 : ℝ) ^ (2 * k + 1 - 1)) / 2 := by
  let M : ℝ := 16 * ((k + 1 : ℕ) : ℝ) ^ 2
  have hM : 0 < M := by positivity
  let u : ℝ → ℝ := steepTransition M
  let b : ℝ → ℝ := fun s ↦ ((8 * k + 1 : ℕ) : ℝ) * (1 - u s) * Real.cos ((k : ℝ) * Real.pi * u s)
  obtain ⟨t, ht0, htn, ht_mono, ht_spec⟩ := exists_steepTransition_knotSeq hM (by omega)
    (y := oddKnotY k) (oddKnotY_zero k) (oddKnotY_top k) (fun _ hj ↦ oddKnotY_strictMono hj)
  have hb0_pos : 0 < b 0 := by
    simp only [b, u, steepTransition_zero_of_nonpos hM le_rfl, sub_zero, mul_one, mul_zero,
      Real.cos_zero]; positivity
  have hb_one : ∀ s ≥ 1, b s = 0 := fun s hs ↦ by
    simp [b, u, steepTransition_one_of_one_le hM hs]
  have ht_pos : ∀ j, 1 ≤ j → j ≤ 2 * k + 1 → 0 < t j :=
    fun j hj1 hjn ↦ pos_of_strictMono_nat' (by rw [ht0]) ht_mono hj1 hjn
  have hb_odd_t : ∀ m, m < k → b (t (2 * m + 1)) = 0 := by
    intro m hm
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have harg : (k : ℝ) * Real.pi * u (t (2 * m + 1)) =
        ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
      dsimp only [u]; rw [(ht_spec (2 * m + 1) (by omega)).2, oddKnotY_of_lt (by omega) (by omega)]
      push_cast; field_simp
    have hcos0 : Real.cos (((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 0 :=
      Real.cos_eq_zero_iff.mpr ⟨m, by push_cast; ring⟩
    dsimp only [b]; rw [harg, hcos0, mul_zero]
  have hb_even_t : ∀ m, m ≤ k → t (2 * m) < b (t (2 * m)) ^ 2 := by
    intro m hm; rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · rw [ht0]; exact sq_pos_of_pos hb0_pos
    · obtain ⟨ht_mem, hu_eq⟩ := ht_spec (2 * m) (by omega)
      rcases eq_or_lt_of_le hm with rfl | hm_lt
      · have hy_eq := oddKnotY_two_mul_self hm_pos
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        have harg : (m : ℝ) * Real.pi * u (t (2 * m)) = (m : ℝ) * Real.pi - Real.pi / 4 := by
          dsimp only [u]; rw [hu_eq, hy_eq]; field_simp
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hcos_sq : Real.cos ((m : ℝ) * Real.pi * u (t (2 * m))) ^ 2 = 1 / 2 := by
          rw [harg, Real.cos_nat_mul_pi_sub, mul_pow, ← pow_mul, mul_comm m 2,
            neg_one_pow_two_mul', one_mul, Real.cos_pi_div_four, div_pow, hsq2]; norm_num
        have h1u : 1 - u (t (2 * m)) = 1 / (4 * (m : ℝ)) := by
          dsimp only [u]; rw [hu_eq, hy_eq]; field_simp; ring
        have hb_sq : 1 < b (t (2 * m)) ^ 2 := by
          dsimp only [b]; rw [mul_pow, mul_pow, h1u, hcos_sq]
          rw [show (((8 * m + 1 : ℕ) : ℝ) ^ 2 * (1 / (4 * (m : ℝ))) ^ 2 * (1 / 2)) =
              ((8 * (m : ℝ) + 1) ^ 2) / (32 * (m : ℝ) ^ 2) by push_cast; ring]
          rw [one_lt_div (by positivity)]
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          nlinarith
        linarith [ht_mem.2]
      · have hy_eq := oddKnotY_of_lt (k := k) (j := 2 * m) (by omega) (by omega)
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have harg : (k : ℝ) * Real.pi * u (t (2 * m)) = (m : ℝ) * Real.pi := by
          dsimp only [u]; rw [hu_eq, hy_eq]; push_cast; field_simp
        have hcos_sq : Real.cos ((k : ℝ) * Real.pi * u (t (2 * m))) ^ 2 = 1 := by
          rw [harg, Real.cos_nat_mul_pi, ← pow_mul, mul_comm m 2, neg_one_pow_two_mul']
        have h1u : 1 / (k : ℝ) ≤ 1 - u (t (2 * m)) := by
          dsimp only [u]
          rw [hu_eq, hy_eq, le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity),
            div_le_one (by positivity)]
          have hm_le : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ k)
          push_cast; nlinarith
        have hb_sq : 1 < b (t (2 * m)) ^ 2 := by
          dsimp only [b]; rw [mul_pow, mul_pow, hcos_sq, mul_one]
          have h1 : (8 * (k : ℝ) + 1) * (1 / (k : ℝ)) ≤
              ((8 * k + 1 : ℕ) : ℝ) * (1 - u (t (2 * m))) := by
            push_cast; exact mul_le_mul_of_nonneg_left h1u (by positivity)
          have h2 : 8 < (8 * (k : ℝ) + 1) * (1 / (k : ℝ)) := by
            rw [mul_one_div, lt_div_iff₀ (by positivity)]; linarith
          nlinarith
        linarith [ht_mem.2]
  have hu_mono := steepTransition_strictMonoOn hM
  exact stereographicBlochField_nested_charges (n := 2 * k + 1) (b := b) (t := t)
    (by omega) ⟨k, rfl⟩
    ((contDiff_const.mul (contDiff_const.sub (steepTransition_contDiff hM))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul (steepTransition_contDiff hM))))
    hb0_pos.ne' hb_one ht0 htn ht_mono
    (fun j hj1 hjk ↦ by
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm1 : 1 ≤ m := by omega
        refine Or.inr ⟨?_, (show m + m = 2 * m by omega) ▸ hb_even_t m (by omega)⟩
        rw [(show m + m - 1 = 2 * (m - 1) + 1 by omega), hb_odd_t (m - 1) (by omega), sq, mul_zero]
        exact ht_pos (2 * (m - 1) + 1) (by omega) (by omega)
      · refine Or.inl ⟨(show 2 * m + 1 - 1 = 2 * m by omega) ▸ hb_even_t m (by omega), ?_⟩
        rcases eq_or_lt_of_le (by omega : m ≤ k) with rfl | hmk
        · rw [htn, hb_one 1 le_rfl, sq, mul_zero]; norm_num
        · rw [hb_odd_t m hmk, sq, mul_zero]; exact ht_pos (2 * m + 1) (by omega) (by omega))
    (fun s hs ↦ by
      have hsub : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans (ht_spec 1 (by omega)).1.2⟩
      have h1 := hu_mono hsub (ht_spec 1 (by omega)).1 hs.2
      rw [(ht_spec 1 (by omega)).2] at h1
      by_cases hk0 : k = 0
      · subst hk0
        have h1' : steepTransition M s < 1 := by simpa [oddKnotY_top] using h1
        exact mul_ne_zero (mul_ne_zero (by norm_num : ((8 * 0 + 1 : ℕ) : ℝ) ≠ 0)
          (sub_pos.mpr h1').ne') (by simp)
      · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        rw [oddKnotY_of_lt le_rfl (by omega)] at h1
        have hu_lt1 : steepTransition M s < 1 := by
          have h12 : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          linarith
        have hku_hi : (k : ℝ) * steepTransition M s < 1 / 2 := by
          rw [lt_div_iff₀ (by linarith)] at h1; push_cast at h1; linarith
        have hu_nn := (steepTransition_pos_of_pos hM hs.1).le
        have hcos_ne : Real.cos ((k : ℝ) * Real.pi * steepTransition M s) ≠ 0 := by
          rw [show (k : ℝ) * Real.pi * steepTransition M s =
            Real.pi * ((k : ℝ) * steepTransition M s) by ring]
          exact cos_mul_pi_ne_zero_of_Ioo (m :=
            0) (by push_cast; nlinarith) (by push_cast; linarith)
        exact mul_ne_zero (mul_ne_zero (by positivity) (sub_pos.mpr hu_lt1).ne') hcos_ne)
    (fun j hj1 hjk hodd s hs ↦ by
      rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm1 : 1 ≤ m := by omega
        have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hsub : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(ht_spec (m + m - 1) (by omega)).1.1.trans hs.1.le,
           hs.2.le.trans (ht_spec (m + m + 1) (by omega)).1.2⟩
        have h1 := hu_mono hsub (ht_spec (m + m + 1) (by omega)).1 hs.2
        have h0 := hu_mono (ht_spec (m + m - 1) (by omega)).1 hsub hs.1
        rw [(ht_spec (m + m + 1) (by omega)).2] at h1
        rw [(ht_spec (m + m - 1) (by omega)).2] at h0
        have hy0 : oddKnotY k (m + m - 1) = ((2 * m - 1 : ℕ) : ℝ) / (2 * (k : ℝ)) := by
          rw [(show m + m - 1 = 2 * m - 1 by omega)]; exact oddKnotY_of_lt (by omega) (by omega)
        rw [hy0, div_lt_iff₀ (by linarith), Nat.cast_sub (by omega : 1 ≤ 2 * m)] at h0
        push_cast at h0
        have hu_lt1 : steepTransition M s < 1 := by
          rcases eq_or_lt_of_le (by omega : m ≤ k) with rfl | hmk
          · rw [(show m + m + 1 = 2 * m + 1 by omega), oddKnotY_top] at h1; exact h1
          · rw [(show m + m + 1 = 2 * m + 1 by omega),
              oddKnotY_of_lt (by omega) (by omega)] at h1
            have h12 : ((2 * m + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
              rw [div_le_one (by linarith)]
              exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * k)
            linarith
        have hu_hi : (k : ℝ) * steepTransition M s < (m : ℝ) + 1 / 2 := by
          rcases eq_or_lt_of_le (by omega : m ≤ k) with rfl | hmk
          · rw [(show m + m + 1 = 2 * m + 1 by omega), oddKnotY_top] at h1; nlinarith
          · rw [(show m + m + 1 = 2 * m + 1 by omega),
              oddKnotY_of_lt (by omega) (by omega), lt_div_iff₀ (by linarith)] at h1
            push_cast at h1; linarith
        have hcos_ne : Real.cos ((k : ℝ) * Real.pi * steepTransition M s) ≠ 0 := by
          rw [show (k : ℝ) * Real.pi * steepTransition M s =
            Real.pi * ((k : ℝ) * steepTransition M s) by ring]
          exact cos_mul_pi_ne_zero_of_Ioo (m := m) (by push_cast; linarith) (by push_cast; linarith)
        exact mul_ne_zero (mul_ne_zero (by positivity) (sub_pos.mpr hu_lt1).ne') hcos_ne
      · obtain ⟨l, hl⟩ := hodd; omega)

/-- **Existence of smooth compactly supported nested $n\pi$-twisted Skyrmions for every
$n \ge 1$ (`main.tex:245, 253`, ``)**: for every integer $n \ge 1$, there
exists a $C^\infty$ unit spin field `v` supported in `Metric.ball 0 1` (`v p = unitVertical` for
`‖p‖ ≥ 1`) and strictly increasing radii `0 < r 1 < r 2 < ... < r n < 1` of equatorial nodal
circles (`v p 2 = 0` on `Metric.sphere 0 (r j)`) with exact regional charges
`-((-1 : ℝ) ^ (n - 1)) / 2` (central disc), `0` (each inner band), `-1 / 2` (outer band), and
total charge `-(1 + (-1 : ℝ) ^ (n - 1)) / 2`. -/
theorem exists_smooth_nested_nPi_skyrmion (n : ℕ) (hn : 1 ≤ n) :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (r : ℕ → ℝ),
      ContDiff ℝ ∞ v ∧
      (∀ p, ‖v p‖ = 1) ∧
      (∀ p, 1 ≤ ‖p‖ → v p = unitVertical) ∧
      0 < r 1 ∧
      (∀ j, 1 ≤ j → j < n → r j < r (j + 1)) ∧
      r n < 1 ∧
      (∀ j, 1 ≤ j → j ≤ n → ∀ p ∈ Metric.sphere 0 (r j), v p 2 = 0) ∧
      skyrmionCharge (Metric.closedBall 0 (r 1)) v = -((-1 : ℝ) ^ (n - 1)) / 2 ∧
      (∀ j, 1 ≤ j → j < n →
        skyrmionCharge {p | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)} v = 0) ∧
      skyrmionCharge {p | r n ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1} v = -1 / 2 ∧
      skyrmionCharge (Metric.closedBall 0 1) v = -(1 + (-1 : ℝ) ^ (n - 1)) / 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨r, hr1, hr_mono, hrn, heq, hdisc, hinner, houter, htot⟩ :=
      evenTwistedSkyrmion_nested_charges (by omega : 1 ≤ k)
    exact ⟨evenTwistedSkyrmion k, r, contDiff_evenTwistedSkyrmion k,
      fun p ↦ norm_rationalPairField_eq_one (fun _ hs ↦ (evenTwistedSkyrmion_den_pos k hs).ne') p,
      fun _ hp ↦ evenTwistedSkyrmion_eq_unitVertical_of_ge_one k hp,
      hr1, hr_mono, hrn, heq, hdisc, hinner, houter, htot⟩
  · obtain ⟨r, hr1, hr_mono, hrn, heq, hdisc, hinner, houter, htot⟩ :=
      oddTwistedSkyrmion_nested_charges k
    let M : ℝ := 16 * ((k + 1 : ℕ) : ℝ) ^ 2
    let b : ℝ → ℝ := fun s ↦ ((8 * k + 1 : ℕ) : ℝ) * (1 - steepTransition M s) *
      Real.cos ((k : ℝ) * Real.pi * steepTransition M s)
    have hb0_ne : b 0 ≠ 0 := by
      simp only [b, steepTransition_zero_of_nonpos (by positivity : (0 : ℝ) < M) le_rfl, sub_zero,
        mul_one, mul_zero, Real.cos_zero]; positivity
    refine ⟨oddTwistedSkyrmion k, r,
      contDiff_stereographicBlochField
        ((contDiff_const.mul (contDiff_const.sub (steepTransition_contDiff (by positivity)))).mul
          (Real.contDiff_cos.comp (contDiff_const.mul (steepTransition_contDiff (by positivity)))))
        hb0_ne,
      norm_stereographicBlochField_eq_one hb0_ne, fun p hp ↦ ?_,
      hr1, hr_mono, hrn, heq, hdisc, hinner, houter, htot⟩
    refine stereographicBlochField_eq_unitVertical_of_not_mem_ball (fun s hs ↦ ?_)
      (by rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hp)
    rw [steepTransition_one_of_one_le (by positivity : (0 : ℝ) < M) hs]; ring

/-- **Exact regional and total Skyrmion charges of `smoothSkyrmionium`**: there exist concentric
equatorial nodal circles $0 < r_1 < r_2 < 1$ (`smoothSkyrmionium p 2 = 0` on both circles)
decomposing `Metric.closedBall 0 1` into a central disc of charge `+1/2`, an inner band of charge
`0`, and an outer band of charge `-1/2`, with total Skyrmion charge `0`. -/
theorem skyrmionCharge_smoothSkyrmionium_regions :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < 1 ∧
      (∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₁, smoothSkyrmionium p 2 = 0) ∧
      (∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₂, smoothSkyrmionium p 2 = 0) ∧
      skyrmionCharge (Metric.closedBall 0 r₁) smoothSkyrmionium = 1 / 2 ∧
      skyrmionCharge {p | r₁ ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r₂} smoothSkyrmionium = 0 ∧
      skyrmionCharge {p | r₂ ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1} smoothSkyrmionium = -1 / 2 ∧
      skyrmionCharge (Metric.closedBall 0 1) smoothSkyrmionium = 0 := by
  let u : ℝ → ℝ := steepTransition 64
  let P : ℝ → ℝ := fun s ↦ Real.sin (skyrmioniumPhase s)
  let Q : ℝ → ℝ := fun s ↦ Real.cos (skyrmioniumPhase s)
  let g : ℝ → ℝ := fun s ↦ Q s ^ 2 - s * P s ^ 2
  have hM : (0 : ℝ) < 64 := by norm_num
  have hv_eq : smoothSkyrmionium = rationalPairField P Q := rfl
  have hD_ne : ∀ s ≥ 0, Q s ^ 2 + s * P s ^ 2 ≠ 0 :=
    fun s hs ↦ (smoothSkyrmionium_den_pos hs).ne'
  let y : ℕ → ℝ := fun j ↦ if j = 0 then 0 else if j = 1 then 1 / 3 else 1
  obtain ⟨t, ht0, htn, ht_mono, ht_spec⟩ := exists_steepTransition_knotSeq hM (n := 2) (by omega)
    (y := y) (by simp [y]) (by simp [y]) fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num [y]
  have hy0 : y 0 = 0 := rfl
  have hy1 : y 1 = 1 / 3 := by norm_num [y]
  have hy2 : y 2 = 1 := by norm_num [y]
  have ht1_pos : 0 < t 1 := ht0 ▸ ht_mono 0 (by omega)
  have hg0 : 0 < g (t 0) := by
    have hθ0 : skyrmioniumPhase (t 0) = Real.pi / 4 := by
      dsimp only [skyrmioniumPhase]; rw [ht0, steepTransition_zero_of_nonpos hM le_rfl]; ring
    dsimp only [g, P, Q]; rw [hθ0, ht0, Real.cos_pi_div_four]
    simp only [zero_mul, sub_zero, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hg1 : g (t 1) < 0 := by
    have hθ1 : skyrmioniumPhase (t 1) = Real.pi / 2 := by
      dsimp only [skyrmioniumPhase]; rw [(ht_spec 1 (by omega)).2.trans hy1]; ring
    dsimp only [g, P, Q]; rw [hθ1, Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith
  have hg2 : 0 < g (t 2) := by
    have hθ2 : skyrmioniumPhase (t 2) = Real.pi := by
      dsimp only [skyrmioniumPhase]; rw [htn, steepTransition_one_of_one_le hM le_rfl]; ring
    dsimp only [g, P, Q]; rw [hθ2, htn, Real.cos_pi, Real.sin_pi]; norm_num
  have hθ_cont : Continuous skyrmioniumPhase :=
    continuous_const.add (continuous_const.mul (steepTransition_contDiff hM).continuous)
  obtain ⟨r, hr1, hr_mono, hr2, hr_root⟩ := exists_root_radii_of_alternating (n := 2) (by omega)
    ht0 htn ht_mono (((Real.continuous_cos.comp hθ_cont).pow 2).sub
      (continuous_id.mul ((Real.continuous_sin.comp hθ_cont).pow 2))) fun j _ _ ↦ by
        rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · exact Or.inr ⟨hg0, hg1⟩
        · exact Or.inl ⟨hg1, hg2⟩
  have hr_pos : ∀ j, 1 ≤ j → j ≤ 2 → 0 < r j := fun j hj1 hj2 ↦ by
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;>
      linarith [hr1, hr_mono 1 le_rfl (by omega)]
  have heq : ∀ j, 1 ≤ j → j ≤ 2 →
      ∀ p ∈ Metric.sphere (0 : Euc2) (r j), smoothSkyrmionium p 2 = 0 := by
    intro j hj1 hj2 p hp; rw [Metric.mem_sphere, dist_zero_right] at hp
    have hs_p : p 0 ^ 2 + p 1 ^ 2 = r j ^ 2 := by rw [norm_sq_eucl2', hp]
    have hgj : g (r j ^ 2) = 0 := (hr_root j hj1 hj2).2
    dsimp only [g] at hgj; rw [hv_eq, rationalPairField_apply_two, hs_p, hgj, zero_div]
  have hw : ∀ j, 1 ≤ j → j ≤ 2 →
      equatorialWindingNumber smoothSkyrmionium 0 (r j) = (1 : ℤ) := fun j hj1 hj2 ↦
    smoothSkyrmionium_eq_rationalPair ▸
      rationalPairField_sincos_winding_one (hr_pos j hj1 hj2) (hr_root j hj1 hj2).2
  have hu_mono := steepTransition_strictMonoOn hM
  have hp_disc : ∀ p ∈ Metric.closedBall (0 : Euc2) (r 1),
      1 + ((-1 : ℝ) ^ 2 * 1) * smoothSkyrmionium p 2 ≠ 0 := by
    intro p hp; rw [Metric.mem_closedBall, dist_zero_right] at hp
    have hs_le : p 0 ^ 2 + p 1 ^ 2 ≤ r 1 ^ 2 := by
      rw [norm_sq_eucl2']; exact pow_le_pow_left₀ (norm_nonneg p) hp 2
    have hsp : p 0 ^ 2 + p 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (hs_le.trans_lt (hr_root 1 le_rfl (by omega)).1.2).le.trans
        (ht_spec 1 (by omega)).1.2⟩
    have hu_nn : 0 ≤ u (p 0 ^ 2 + p 1 ^ 2) :=
      (steepTransition_zero_of_nonpos hM le_rfl).symm.trans_le
        (hu_mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hsp hsp.1)
    have hu_lt := (hu_mono hsp (ht_spec 1 (by omega)).1
      (hs_le.trans_lt (hr_root 1 le_rfl (by omega)).1.2)).trans_eq
        ((ht_spec 1 (by omega)).2.trans hy1)
    have hcos_ne : Q (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by dsimp only [skyrmioniumPhase]; nlinarith [Real.pi_pos],
       by dsimp only [skyrmioniumPhase]; nlinarith [Real.pi_pos]⟩).ne'
    rw [show ((-1 : ℝ) ^ 2 * 1) = (1 : ℝ) by norm_num, hv_eq, rationalPairField_apply_two]
    exact (rationalPairField_pole_avoidance (hD_ne _ (by positivity))).1 hcos_ne
  have hp_inner : ∀ j, 1 ≤ j → j < 2 →
      ∀ p ∈ {p : Euc2 | r j ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ r (j + 1)},
        1 + ((-1 : ℝ) ^ (2 - j) * 1) * smoothSkyrmionium p 2 ≠ 0 := by
    intro j hj1 hj2 p hp; obtain rfl : j = 1 := by omega
    simp only [Set.mem_ofPred_eq, sub_zero] at hp
    have hs_ge : r 1 ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
      rw [norm_sq_eucl2']; exact pow_le_pow_left₀ hr1.le hp.1 2
    have hs_le : p 0 ^ 2 + p 1 ^ 2 ≤ r 2 ^ 2 := by
      rw [norm_sq_eucl2']; exact pow_le_pow_left₀ (norm_nonneg p) hp.2 2
    have hsp : p 0 ^ 2 + p 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (hs_le.trans_lt (hr_root 2 (by omega) le_rfl).1.2).le.trans
        (ht_spec 2 le_rfl).1.2⟩
    have hu_gt := ((ht_spec 0 (by omega)).2.trans hy0).symm.trans_lt
      (hu_mono (ht_spec 0 (by omega)).1 hsp ((hr_root 1 le_rfl (by omega)).1.1.trans_le hs_ge))
    have hu_lt := (hu_mono hsp (ht_spec 2 le_rfl).1
      (hs_le.trans_lt (hr_root 2 (by omega) le_rfl).1.2)).trans_eq ((ht_spec 2 le_rfl).2.trans hy2)
    have hsin_ne : P (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
      (by dsimp only [skyrmioniumPhase]; nlinarith [Real.pi_pos])
      (by dsimp only [skyrmioniumPhase]; nlinarith [Real.pi_pos])).ne'
    rw [show ((-1 : ℝ) ^ (2 - 1) * 1) = (-1 : ℝ) by norm_num, hv_eq, rationalPairField_apply_two]
    exact (rationalPairField_pole_avoidance (hD_ne _ (by positivity))).2
      ((sq_pos_of_pos hr1).trans_le hs_ge) hsin_ne
  have hp_outer : ∀ p ∈ {p : Euc2 | r 2 ≤ ‖p - 0‖ ∧ ‖p - 0‖ ≤ 1},
      1 + (1 : ℝ) * smoothSkyrmionium p 2 ≠ 0 := by
    intro p hp; simp only [Set.mem_ofPred_eq, sub_zero] at hp
    have hs_ge : r 2 ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
      rw [norm_sq_eucl2']; exact pow_le_pow_left₀ (hr_pos 2 (by omega) le_rfl).le hp.1 2
    have hs_le : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
      rw [norm_sq_eucl2']; simpa using pow_le_pow_left₀ (norm_nonneg p) hp.2 2
    have hsp : p 0 ^ 2 + p 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hs_le⟩
    have hu_gt := ((ht_spec 1 (by omega)).2.trans hy1).symm.trans_lt
      (hu_mono (ht_spec 1 (by omega)).1 hsp ((hr_root 2 (by omega) le_rfl).1.1.trans_le hs_ge))
    have hu_le : u (p 0 ^ 2 + p 1 ^ 2) ≤ 1 :=
      (hu_mono.monotoneOn hsp ⟨zero_le_one, le_rfl⟩ hs_le).trans_eq
        (steepTransition_one_of_one_le hM le_rfl)
    have hcos_ne : Q (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by dsimp only [skyrmioniumPhase]; nlinarith [Real.pi_pos])
      (by dsimp only [skyrmioniumPhase]; nlinarith [Real.pi_pos])).ne
    rw [hv_eq, rationalPairField_apply_two]
    exact (rationalPairField_pole_avoidance (hD_ne _ (by positivity))).1 hcos_ne
  obtain ⟨hdisc, hinner, houter, htot⟩ := nested_charges_of_radial_eq_winding (n := 2) (by omega)
    hr1 hr_mono hr2 contDiff_smoothSkyrmionium
    (fun p ↦ norm_rationalPairField_eq_one (fun _ hs ↦ (smoothSkyrmionium_den_pos hs).ne') p)
    heq hw (fun p hp ↦ smoothSkyrmionium_eq_unitVertical_of_ge_one
      (by rw [Metric.mem_sphere, dist_zero_right] at hp; exact hp.ge))
    hp_disc hp_inner hp_outer
  exact ⟨r 1, r 2, hr1, hr_mono 1 le_rfl (by omega), hr2, heq 1 le_rfl (by omega),
    heq 2 (by omega) le_rfl, by rw [hdisc]; norm_num, hinner 1 le_rfl (by omega), houter,
    by rw [htot]; norm_num⟩

end Papers.arxiv_2102_13126

end
