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

public import Papers.arxiv_2102_10178.Derivatives
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Polynomial Derivative Growth Bounds for SK Observables and Surrogates

Calculus closure API showing that finite-volume Sherrington–Kirkpatrick (SK) observables,
symmetrized log-ratios $\mathrm{artanh}(m_i^{[A, B]}(\mathrm{skSymmetrize}\, g))$, $\tanh$, and
smoothed power surrogates $(x^2 + \eta)^{1 + \varepsilon/2}$ are $C^2$ with polynomial growth of
value, first Fréchet derivative, and second Fréchet derivative. This discharges the regularity and
integrability hypotheses of row-wise Gaussian interpolation and Stein integration by parts.

## Main declarations

- **Core predicate and closure**: `Papers.arxiv_2102_10178.PolyDerivBounded`,
  `Papers.arxiv_2102_10178.polyDerivBounded_const`,
  `Papers.arxiv_2102_10178.polyDerivBounded_zero`,
  `Papers.arxiv_2102_10178.polyDerivBounded_id`,
  `Papers.arxiv_2102_10178.PolyDerivBounded.smul`,
  `Papers.arxiv_2102_10178.PolyDerivBounded.neg`,
  `Papers.arxiv_2102_10178.PolyDerivBounded.add`,
  `Papers.arxiv_2102_10178.PolyDerivBounded.sub`,
  `Papers.arxiv_2102_10178.polyDerivBounded_sum`,
  `Papers.arxiv_2102_10178.PolyDerivBounded.mul`,
  `Papers.arxiv_2102_10178.PolyDerivBounded.pow`,
  `Papers.arxiv_2102_10178.PolyDerivBounded.comp_clm`,
  `Papers.arxiv_2102_10178.PolyDerivBounded.scalar_comp`.
- **Scalar nonlinearities and smooth power surrogates**:
  `Papers.arxiv_2102_10178.polyDerivBounded_tanh`, `Papers.arxiv_2102_10178.skPowSurrogate`,
  `Papers.arxiv_2102_10178.abs_rpow_le_skPowSurrogate`,
  `Papers.arxiv_2102_10178.polyDerivBounded_skPowSurrogate`.
- **SK matrix linear maps and observables**:
  `Papers.arxiv_2102_10178.skSymmetrizeCLM`, `Papers.arxiv_2102_10178.skZeroRowCLM`,
  `Papers.arxiv_2102_10178.skBondUpdateZeroCLM`, `Papers.arxiv_2102_10178.skCoordCLM`,
  `Papers.arxiv_2102_10178.polyDerivBounded_entry`,
  `Papers.arxiv_2102_10178.polyDerivBounded_skExpect`,
  `Papers.arxiv_2102_10178.polyDerivBounded_skMag`,
  `Papers.arxiv_2102_10178.polyDerivBounded_skTwoPt`,
  `Papers.arxiv_2102_10178.polyDerivBounded_skThreePt`,
  `Papers.arxiv_2102_10178.polyDerivBounded_skDelta`,
  `Papers.arxiv_2102_10178.polyDerivBounded_skEps`,
  `Papers.arxiv_2102_10178.polyDerivBounded_artanh_skMag_symmetrize`.
- **Gaussian integration and interpolation bridges**:
  `Papers.arxiv_2102_10178.integrable_comp_skScaledMatrix_of_polyDerivBounded`,
  `Papers.arxiv_2102_10178.integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded`,
  `Papers.arxiv_2102_10178.integral_skScaledMatrix_entry_mul_of_polyDerivBounded`.

## Source correspondence

Supports the Gaussian IBP and row-interpolation calculations across Sections 3–6 of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory MeasureTheory Finset Filter
open scoped Topology

section PolyDerivBoundedCore

/-- `Φ : E → ℝ` is globally `C²` and admits uniform polynomial growth bounds on `Φ`,
`fderiv ℝ Φ`, and `fderiv ℝ (fderiv ℝ Φ)`. -/
def PolyDerivBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : E → ℝ) : Prop :=
  ContDiff ℝ 2 Φ ∧ ∃ K : ℝ, ∃ m : ℕ, 0 ≤ K ∧
    ∀ x : E,
      |Φ x| ≤ K * (1 + ‖x‖) ^ m ∧
      ‖fderiv ℝ Φ x‖ ≤ K * (1 + ‖x‖) ^ m ∧
      ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K * (1 + ‖x‖) ^ m

/-- Definitional unfolding of `Papers.arxiv_2102_10178.PolyDerivBounded`. -/
theorem polyDerivBounded_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E → ℝ) :
    PolyDerivBounded Φ ↔
      ContDiff ℝ 2 Φ ∧ ∃ K : ℝ, ∃ m : ℕ, 0 ≤ K ∧
        ∀ x : E,
          |Φ x| ≤ K * (1 + ‖x‖) ^ m ∧
          ‖fderiv ℝ Φ x‖ ≤ K * (1 + ‖x‖) ^ m ∧
          ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ K * (1 + ‖x‖) ^ m := Iff.rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `PolyDerivBounded` implies `ContDiff ℝ 2`. -/
theorem PolyDerivBounded.contDiff {Φ : E → ℝ} (hΦ : PolyDerivBounded Φ) : ContDiff ℝ 2 Φ :=
  hΦ.1

/-- `PolyDerivBounded` implies `ContDiff ℝ 1`. -/
theorem PolyDerivBounded.contDiff_one {Φ : E → ℝ} (hΦ : PolyDerivBounded Φ) : ContDiff ℝ 1 Φ :=
  hΦ.1.of_le one_le_two

/-- `PolyDerivBounded` implies continuity. -/
theorem PolyDerivBounded.continuous {Φ : E → ℝ} (hΦ : PolyDerivBounded Φ) : Continuous Φ :=
  hΦ.1.continuous

/-- Constant real-valued maps satisfy `PolyDerivBounded`. -/
theorem polyDerivBounded_const (c : ℝ) : PolyDerivBounded (fun _ : E ↦ c) := by
  refine ⟨contDiff_const, |c|, 0, abs_nonneg c, fun x ↦ ?_⟩
  have hfd1 : fderiv ℝ (fun _ : E ↦ c) = fun _ ↦ (0 : E →L[ℝ] ℝ) :=
    funext fun y ↦ (hasFDerivAt_const c y).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun _ : E ↦ c)) x = 0 := by
    rw [hfd1]
    exact (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).fderiv
  refine ⟨by simp, ?_, ?_⟩
  · rw [hfd1]; simp [abs_nonneg c]
  · rw [hfd2]; simp [abs_nonneg c]

/-- The zero map satisfies `PolyDerivBounded`. -/
theorem polyDerivBounded_zero : PolyDerivBounded (fun _ : E ↦ (0 : ℝ)) :=
  polyDerivBounded_const 0

/-- The identity map on `ℝ` satisfies `PolyDerivBounded`. -/
theorem polyDerivBounded_id : PolyDerivBounded (id : ℝ → ℝ) := by
  refine ⟨contDiff_id, 1, 1, zero_le_one, fun x ↦ ?_⟩
  have hid : fderiv ℝ (id : ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.id ℝ ℝ :=
    funext fun y ↦ (hasFDerivAt_id y).fderiv
  have h1 : |x| ≤ 1 * (1 + ‖x‖) ^ 1 := by
    rw [Real.norm_eq_abs, pow_one, one_mul]; linarith [abs_nonneg x]
  have h2 : ‖fderiv ℝ (id : ℝ → ℝ) x‖ ≤ 1 * (1 + ‖x‖) ^ 1 := by
    rw [hid, pow_one, one_mul]
    calc ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      _ ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have h3 : ‖fderiv ℝ (fderiv ℝ (id : ℝ → ℝ)) x‖ ≤ 1 * (1 + ‖x‖) ^ 1 := by
    have hfd2 : fderiv ℝ (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) x = 0 :=
      (hasFDerivAt_const _ x).fderiv
    rw [hid, hfd2]
    simp only [norm_zero, one_mul, pow_one]
    linarith [norm_nonneg x]
  exact ⟨h1, h2, h3⟩

/-- Scalar multiplication preserves `PolyDerivBounded`. -/
theorem PolyDerivBounded.smul (c : ℝ) {f : E → ℝ} (hf : PolyDerivBounded f) :
    PolyDerivBounded (fun x ↦ c * f x) := by
  rcases hf with ⟨hcd, K, m, hK, hbd⟩
  refine ⟨contDiff_const.mul hcd, |c| * K, m, mul_nonneg (abs_nonneg c) hK, fun x ↦ ?_⟩
  have hD1 : fderiv ℝ (fun y ↦ c * f y) = fun y ↦ c • fderiv ℝ f y := funext fun y ↦
    ((hcd.differentiable two_ne_zero y).hasFDerivAt.const_mul c).fderiv
  have hD2 : fderiv ℝ (fderiv ℝ (fun y ↦ c * f y)) x = c • fderiv ℝ (fderiv ℝ f) x := by
    rw [hD1]
    exact (((hcd.contDiffAt (x := x)).hasFDerivAt_fderiv le_rfl).const_smul c).fderiv
  have hbx := hbd x
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hbx.1 (abs_nonneg c)
  · rw [hD1, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbx.2.1 (abs_nonneg c)
  · rw [hD2, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbx.2.2 (abs_nonneg c)

/-- Negation preserves `PolyDerivBounded`. -/
theorem PolyDerivBounded.neg {f : E → ℝ} (hf : PolyDerivBounded f) :
    PolyDerivBounded (fun x ↦ -f x) := by
  simpa using hf.smul (-1)

/-- Addition preserves `PolyDerivBounded`. -/
theorem PolyDerivBounded.add {f g : E → ℝ} (hf : PolyDerivBounded f) (hg : PolyDerivBounded g) :
    PolyDerivBounded (fun x ↦ f x + g x) := by
  rcases hf with ⟨hcf, Kf, mf, hKf, hbf⟩
  rcases hg with ⟨hcg, Kg, mg, hKg, hbg⟩
  refine ⟨hcf.add hcg, Kf + Kg, max mf mg, add_nonneg hKf hKg, fun x ↦ ?_⟩
  have hD1 : fderiv ℝ (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y + fderiv ℝ g y :=
    Filter.Eventually.of_forall fun y ↦
      ((hcf.differentiable two_ne_zero y).hasFDerivAt.add
        (hcg.differentiable two_ne_zero y).hasFDerivAt).fderiv
  have hD2 : fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
    rw [hD1.fderiv_eq]
    exact ((hcf.contDiffAt.hasFDerivAt_fderiv le_rfl).add
      (hcg.contDiffAt.hasFDerivAt_fderiv le_rfl)).fderiv
  have h1x : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hpowf : (1 + ‖x‖) ^ mf ≤ (1 + ‖x‖) ^ max mf mg :=
    pow_le_pow_right₀ h1x (le_max_left mf mg)
  have hpowg : (1 + ‖x‖) ^ mg ≤ (1 + ‖x‖) ^ max mf mg :=
    pow_le_pow_right₀ h1x (le_max_right mf mg)
  have hfbd := hbf x
  have hgbd := hbg x
  refine ⟨?_, ?_, ?_⟩
  · calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
      _ ≤ Kf * (1 + ‖x‖) ^ mf + Kg * (1 + ‖x‖) ^ mg := add_le_add hfbd.1 hgbd.1
      _ ≤ Kf * (1 + ‖x‖) ^ max mf mg + Kg * (1 + ‖x‖) ^ max mf mg :=
          add_le_add (mul_le_mul_of_nonneg_left hpowf hKf) (mul_le_mul_of_nonneg_left hpowg hKg)
      _ = (Kf + Kg) * (1 + ‖x‖) ^ max mf mg := by ring
  · rw [hD1.eq_of_nhds]
    calc ‖fderiv ℝ f x + fderiv ℝ g x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := norm_add_le _ _
      _ ≤ Kf * (1 + ‖x‖) ^ mf + Kg * (1 + ‖x‖) ^ mg := add_le_add hfbd.2.1 hgbd.2.1
      _ ≤ Kf * (1 + ‖x‖) ^ max mf mg + Kg * (1 + ‖x‖) ^ max mf mg :=
          add_le_add (mul_le_mul_of_nonneg_left hpowf hKf) (mul_le_mul_of_nonneg_left hpowg hKg)
      _ = (Kf + Kg) * (1 + ‖x‖) ^ max mf mg := by ring
  · rw [hD2]
    calc ‖fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x‖
        ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ + ‖fderiv ℝ (fderiv ℝ g) x‖ := norm_add_le _ _
      _ ≤ Kf * (1 + ‖x‖) ^ mf + Kg * (1 + ‖x‖) ^ mg := add_le_add hfbd.2.2 hgbd.2.2
      _ ≤ Kf * (1 + ‖x‖) ^ max mf mg + Kg * (1 + ‖x‖) ^ max mf mg :=
          add_le_add (mul_le_mul_of_nonneg_left hpowf hKf) (mul_le_mul_of_nonneg_left hpowg hKg)
      _ = (Kf + Kg) * (1 + ‖x‖) ^ max mf mg := by ring

/-- Subtraction preserves `PolyDerivBounded`. -/
theorem PolyDerivBounded.sub {f g : E → ℝ} (hf : PolyDerivBounded f) (hg : PolyDerivBounded g) :
    PolyDerivBounded (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sums preserve `PolyDerivBounded`. -/
theorem polyDerivBounded_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, PolyDerivBounded (f i)) :
    PolyDerivBounded (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyDerivBounded_zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Pointwise multiplication preserves `PolyDerivBounded`. -/
theorem PolyDerivBounded.mul {f g : E → ℝ} (hf : PolyDerivBounded f) (hg : PolyDerivBounded g) :
    PolyDerivBounded (fun x ↦ f x * g x) := by
  rcases hf with ⟨hcf, Kf, mf, hKf, hbf⟩
  rcases hg with ⟨hcg, Kg, mg, hKg, hbg⟩
  refine ⟨hcf.mul hcg, 4 * Kf * Kg, mf + mg, by positivity, fun x ↦ ?_⟩
  have hD1 : fderiv ℝ (fun y ↦ f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    ((hcf.differentiable two_ne_zero x).hasFDerivAt.mul
      (hcg.differentiable two_ne_zero x).hasFDerivAt).fderiv
  have hfbd := hbf x
  have hgbd := hbg x
  have h1x : (0 : ℝ) ≤ (1 + ‖x‖) ^ (mf + mg) := by positivity
  have hpow : (1 + ‖x‖) ^ mf * (1 + ‖x‖) ^ mg = (1 + ‖x‖) ^ (mf + mg) := (pow_add _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    calc |f x| * |g x| ≤ (Kf * (1 + ‖x‖) ^ mf) * (Kg * (1 + ‖x‖) ^ mg) :=
          mul_le_mul hfbd.1 hgbd.1 (abs_nonneg _) (by positivity)
      _ = Kf * Kg * (1 + ‖x‖) ^ (mf + mg) := by rw [← hpow]; ring
      _ ≤ 4 * Kf * Kg * (1 + ‖x‖) ^ (mf + mg) := by nlinarith [mul_nonneg hKf hKg]
  · rw [hD1]
    have hnorm : ‖f x • fderiv ℝ g x + g x • fderiv ℝ f x‖ ≤
        |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        simp [norm_smul, Real.norm_eq_abs]
    calc ‖f x • fderiv ℝ g x + g x • fderiv ℝ f x‖
        ≤ |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := hnorm
      _ ≤ (Kf * (1 + ‖x‖) ^ mf) * (Kg * (1 + ‖x‖) ^ mg) +
          (Kg * (1 + ‖x‖) ^ mg) * (Kf * (1 + ‖x‖) ^ mf) :=
          add_le_add (mul_le_mul hfbd.1 hgbd.2.1 (norm_nonneg _) (by positivity))
            (mul_le_mul hgbd.1 hfbd.2.1 (norm_nonneg _) (by positivity))
      _ = 2 * Kf * Kg * (1 + ‖x‖) ^ (mf + mg) := by rw [← hpow]; ring
      _ ≤ 4 * Kf * Kg * (1 + ‖x‖) ^ (mf + mg) := by nlinarith [mul_nonneg hKf hKg]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h2 : fderiv ℝ (fderiv ℝ (f * g)) x v w =
        f x * fderiv ℝ (fderiv ℝ g) x v w + g x * fderiv ℝ (fderiv ℝ f) x v w +
          fderiv ℝ f x v * fderiv ℝ g x w + fderiv ℝ g x v * fderiv ℝ f x w :=
      TauCeti.fderiv_fderiv_mul_apply hcf.contDiffAt hcg.contDiffAt v w
    change |fderiv ℝ (fderiv ℝ (f * g)) x v w| ≤ _
    rw [h2]
    have ht1 : |f x * fderiv ℝ (fderiv ℝ g) x v w| ≤
        Kf * Kg * (1 + ‖x‖) ^ (mf + mg) * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      have hvw : |fderiv ℝ (fderiv ℝ g) x v w| ≤
          ‖fderiv ℝ (fderiv ℝ g) x‖ * ‖v‖ * ‖w‖ := by
        simpa [Real.norm_eq_abs] using
          ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ g) x) v w
      calc |f x| * |fderiv ℝ (fderiv ℝ g) x v w|
          ≤ (Kf * (1 + ‖x‖) ^ mf) * (Kg * (1 + ‖x‖) ^ mg * ‖v‖ * ‖w‖) :=
            mul_le_mul hfbd.1 (hvw.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hgbd.2.2 (norm_nonneg v)) (norm_nonneg w)))
              (abs_nonneg _) (by positivity)
        _ = Kf * Kg * (1 + ‖x‖) ^ (mf + mg) * ‖v‖ * ‖w‖ := by rw [← hpow]; ring
    have ht2 : |g x * fderiv ℝ (fderiv ℝ f) x v w| ≤
        Kf * Kg * (1 + ‖x‖) ^ (mf + mg) * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      have hvw : |fderiv ℝ (fderiv ℝ f) x v w| ≤
          ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖w‖ := by
        simpa [Real.norm_eq_abs] using
          ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ f) x) v w
      calc |g x| * |fderiv ℝ (fderiv ℝ f) x v w|
          ≤ (Kg * (1 + ‖x‖) ^ mg) * (Kf * (1 + ‖x‖) ^ mf * ‖v‖ * ‖w‖) :=
            mul_le_mul hgbd.1 (hvw.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hfbd.2.2 (norm_nonneg v)) (norm_nonneg w)))
              (abs_nonneg _) (by positivity)
        _ = Kf * Kg * (1 + ‖x‖) ^ (mf + mg) * ‖v‖ * ‖w‖ := by rw [← hpow]; ring
    have ht3 : |fderiv ℝ f x v * fderiv ℝ g x w| ≤
        Kf * Kg * (1 + ‖x‖) ^ (mf + mg) * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      have hv0 : |fderiv ℝ f x v| ≤ ‖fderiv ℝ f x‖ * ‖v‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) v
      have hv : |fderiv ℝ f x v| ≤ Kf * (1 + ‖x‖) ^ mf * ‖v‖ :=
        hv0.trans (mul_le_mul_of_nonneg_right hfbd.2.1 (norm_nonneg v))
      have hw0 : |fderiv ℝ g x w| ≤ ‖fderiv ℝ g x‖ * ‖w‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ g x) w
      have hw : |fderiv ℝ g x w| ≤ Kg * (1 + ‖x‖) ^ mg * ‖w‖ :=
        hw0.trans (mul_le_mul_of_nonneg_right hgbd.2.1 (norm_nonneg w))
      calc |fderiv ℝ f x v| * |fderiv ℝ g x w|
          ≤ (Kf * (1 + ‖x‖) ^ mf * ‖v‖) * (Kg * (1 + ‖x‖) ^ mg * ‖w‖) :=
            mul_le_mul hv hw (abs_nonneg _) (by positivity)
        _ = Kf * Kg * (1 + ‖x‖) ^ (mf + mg) * ‖v‖ * ‖w‖ := by rw [← hpow]; ring
    have ht4 : |fderiv ℝ g x v * fderiv ℝ f x w| ≤
        Kf * Kg * (1 + ‖x‖) ^ (mf + mg) * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      have hv0 : |fderiv ℝ g x v| ≤ ‖fderiv ℝ g x‖ * ‖v‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ g x) v
      have hv : |fderiv ℝ g x v| ≤ Kg * (1 + ‖x‖) ^ mg * ‖v‖ :=
        hv0.trans (mul_le_mul_of_nonneg_right hgbd.2.1 (norm_nonneg v))
      have hw0 : |fderiv ℝ f x w| ≤ ‖fderiv ℝ f x‖ * ‖w‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) w
      have hw : |fderiv ℝ f x w| ≤ Kf * (1 + ‖x‖) ^ mf * ‖w‖ :=
        hw0.trans (mul_le_mul_of_nonneg_right hfbd.2.1 (norm_nonneg w))
      calc |fderiv ℝ g x v| * |fderiv ℝ f x w|
          ≤ (Kg * (1 + ‖x‖) ^ mg * ‖v‖) * (Kf * (1 + ‖x‖) ^ mf * ‖w‖) :=
            mul_le_mul hv hw (abs_nonneg _) (by positivity)
        _ = Kf * Kg * (1 + ‖x‖) ^ (mf + mg) * ‖v‖ * ‖w‖ := by rw [← hpow]; ring
    have ha1 := abs_add_le (f x * fderiv ℝ (fderiv ℝ g) x v w)
      (g x * fderiv ℝ (fderiv ℝ f) x v w)
    have ha2 := abs_add_le (f x * fderiv ℝ (fderiv ℝ g) x v w +
      g x * fderiv ℝ (fderiv ℝ f) x v w) (fderiv ℝ f x v * fderiv ℝ g x w)
    have ha3 := abs_add_le (f x * fderiv ℝ (fderiv ℝ g) x v w +
      g x * fderiv ℝ (fderiv ℝ f) x v w + fderiv ℝ f x v * fderiv ℝ g x w)
      (fderiv ℝ g x v * fderiv ℝ f x w)
    linarith

/-- Squaring preserves `PolyDerivBounded`. -/
theorem PolyDerivBounded.sq {f : E → ℝ} (hf : PolyDerivBounded f) :
    PolyDerivBounded (fun x ↦ f x ^ 2) := by
  have hsq : (fun x ↦ f x ^ 2) = fun x ↦ f x * f x := funext fun x ↦ pow_two (f x)
  rw [hsq]
  exact hf.mul hf

/-- Natural-number powers preserve `PolyDerivBounded`. -/
theorem PolyDerivBounded.pow (n : ℕ) {f : E → ℝ} (hf : PolyDerivBounded f) :
    PolyDerivBounded (fun x ↦ f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using polyDerivBounded_const (1 : ℝ)
  | succ k ih => simpa only [pow_succ] using ih.mul hf

/-- Precomposition with a continuous linear map preserves `PolyDerivBounded`. -/
theorem PolyDerivBounded.comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} (hf : PolyDerivBounded f) (L : F →L[ℝ] E) :
    PolyDerivBounded (fun x ↦ f (L x)) := by
  rcases hf with ⟨hcf, K, m, hK, hbd⟩
  refine ⟨hcf.comp L.contDiff, K * (1 + ‖L‖) ^ (m + 2), m, by positivity, fun x ↦ ?_⟩
  have h1Lx : 1 + ‖L x‖ ≤ (1 + ‖L‖) * (1 + ‖x‖) := by
    have hL := L.le_opNorm x
    nlinarith [norm_nonneg x, norm_nonneg L]
  have hpow : (1 + ‖L x‖) ^ m ≤ (1 + ‖L‖) ^ m * (1 + ‖x‖) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1Lx m
  have h1L : (1 : ℝ) ≤ 1 + ‖L‖ := le_add_of_nonneg_right (norm_nonneg L)
  have hL_le1 : ‖L‖ ≤ (1 + ‖L‖) ^ 2 := by nlinarith [norm_nonneg L]
  have hL_le2 : ‖L‖ ^ 2 ≤ (1 + ‖L‖) ^ 2 := by nlinarith [norm_nonneg L]
  have h1_le2 : (1 : ℝ) ≤ (1 + ‖L‖) ^ 2 := by nlinarith [norm_nonneg L]
  have hbx := hbd (L x)
  have hD1 : fderiv ℝ (fun y ↦ f (L y)) x = (fderiv ℝ f (L x)).comp L :=
    ((hcf.differentiable two_ne_zero (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  refine ⟨?_, ?_, ?_⟩
  · calc |f (L x)| ≤ K * (1 + ‖L x‖) ^ m := hbx.1
      _ ≤ K * ((1 + ‖L‖) ^ m * (1 + ‖x‖) ^ m) := mul_le_mul_of_nonneg_left hpow hK
      _ = K * (1 + ‖L‖) ^ m * 1 * (1 + ‖x‖) ^ m := by ring
      _ ≤ K * (1 + ‖L‖) ^ m * (1 + ‖L‖) ^ 2 * (1 + ‖x‖) ^ m := by gcongr
      _ = K * (1 + ‖L‖) ^ (m + 2) * (1 + ‖x‖) ^ m := by rw [pow_add]; ring
  · rw [hD1]
    calc ‖(fderiv ℝ f (L x)).comp L‖
        ≤ ‖fderiv ℝ f (L x)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K * (1 + ‖L x‖) ^ m) * ‖L‖ := mul_le_mul_of_nonneg_right hbx.2.1 (norm_nonneg L)
      _ ≤ (K * ((1 + ‖L‖) ^ m * (1 + ‖x‖) ^ m)) * ‖L‖ := by gcongr
      _ = K * (1 + ‖L‖) ^ m * ‖L‖ * (1 + ‖x‖) ^ m := by ring
      _ ≤ K * (1 + ‖L‖) ^ m * (1 + ‖L‖) ^ 2 * (1 + ‖x‖) ^ m := by gcongr
      _ = K * (1 + ‖L‖) ^ (m + 2) * (1 + ‖x‖) ^ m := by rw [pow_add]; ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h2 := TauCeti.fderiv_fderiv_comp_apply
      (hcf.contDiffAt (x := L x)) (L.contDiff.contDiffAt (x := x)) v w
    have hL1 : fderiv ℝ L x = L := L.fderiv
    have hL2 : fderiv ℝ (fderiv ℝ L) x = 0 := by
      have hfd : fderiv ℝ L = fun _ ↦ L := funext fun y ↦ L.fderiv
      rw [hfd]
      exact (hasFDerivAt_const L x).fderiv
    change |fderiv ℝ (fderiv ℝ (f ∘ L)) x v w| ≤ _
    have h2' : fderiv ℝ (fderiv ℝ (f ∘ L)) x v w = fderiv ℝ (fderiv ℝ f) (L x) (L v) (L w) := by
      rw [h2, hL1, hL2]; simp
    rw [h2']
    have hvw : |fderiv ℝ (fderiv ℝ f) (L x) (L v) (L w)| ≤
        ‖fderiv ℝ (fderiv ℝ f) (L x)‖ * ‖L v‖ * ‖L w‖ := by
      simpa [Real.norm_eq_abs] using
        ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ f) (L x)) (L v) (L w)
    calc |fderiv ℝ (fderiv ℝ f) (L x) (L v) (L w)|
        ≤ ‖fderiv ℝ (fderiv ℝ f) (L x)‖ * (‖L‖ * ‖v‖) * (‖L‖ * ‖w‖) :=
          hvw.trans (mul_le_mul (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _))
            (L.le_opNorm w) (norm_nonneg _) (by positivity))
      _ ≤ (K * (1 + ‖L x‖) ^ m) * (‖L‖ * ‖v‖) * (‖L‖ * ‖w‖) := by gcongr; exact hbx.2.2
      _ ≤ (K * ((1 + ‖L‖) ^ m * (1 + ‖x‖) ^ m)) * (‖L‖ * ‖v‖) * (‖L‖ * ‖w‖) := by gcongr
      _ = K * (1 + ‖L‖) ^ m * ‖L‖ ^ 2 * (1 + ‖x‖) ^ m * ‖v‖ * ‖w‖ := by ring
      _ ≤ K * (1 + ‖L‖) ^ m * (1 + ‖L‖) ^ 2 * (1 + ‖x‖) ^ m * ‖v‖ * ‖w‖ := by gcongr
      _ = K * (1 + ‖L‖) ^ (m + 2) * (1 + ‖x‖) ^ m * ‖v‖ * ‖w‖ := by rw [pow_add]; ring

/-- Postcomposition with a scalar `PolyDerivBounded` function preserves `PolyDerivBounded`. -/
theorem PolyDerivBounded.scalar_comp {ψ : ℝ → ℝ} (hψ : PolyDerivBounded ψ) {f : E → ℝ}
    (hf : PolyDerivBounded f) :
    PolyDerivBounded (fun x ↦ ψ (f x)) := by
  rcases hψ with ⟨hcψ, A, k, hA, hbψ⟩
  rcases hf with ⟨hcf, K, m, hK, hbf⟩
  refine ⟨hcψ.comp hcf, A * (1 + K) ^ (k + 2), k * m + 2 * m, by positivity, fun x ↦ ?_⟩
  have h1fx : 1 + ‖f x‖ ≤ (1 + K) * (1 + ‖x‖) ^ m := by
    have hfx := (hbf x).1
    rw [Real.norm_eq_abs]
    have h1pow : (1 : ℝ) ≤ (1 + ‖x‖) ^ m := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    nlinarith
  have hpowk : (1 + ‖f x‖) ^ k ≤ (1 + K) ^ k * (1 + ‖x‖) ^ (k * m) := by
    calc (1 + ‖f x‖) ^ k ≤ ((1 + K) * (1 + ‖x‖) ^ m) ^ k :=
          pow_le_pow_left₀ (by positivity) h1fx k
      _ = (1 + K) ^ k * (1 + ‖x‖) ^ (k * m) := by rw [mul_pow, ← pow_mul]; ring
  have h1_le_sq : (1 : ℝ) ≤ (1 + K) ^ 2 := by nlinarith
  have hK_le_sq : K ≤ (1 + K) ^ 2 := by nlinarith
  have hK2_le_sq : K ^ 2 + K ≤ (1 + K) ^ 2 := by nlinarith
  have hpowm_ge1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ (2 * m) :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  have hpowm_le2m : (1 + ‖x‖) ^ m ≤ (1 + ‖x‖) ^ (2 * m) :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) (by omega)
  have hbx := hbf x
  have hbψfx := hbψ (f x)
  have hderiv_ψ : |deriv ψ (f x)| ≤ A * (1 + ‖f x‖) ^ k := by
    have h1 : |deriv ψ (f x)| ≤ ‖fderiv ℝ ψ (f x)‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ ψ (f x)) (1 : ℝ)
    exact h1.trans hbψfx.2.1
  have hiter_ψ : |iteratedDeriv 2 ψ (f x)| ≤ A * (1 + ‖f x‖) ^ k := by
    have h1 : |iteratedDeriv 2 ψ (f x)| ≤ ‖fderiv ℝ (fderiv ℝ ψ) (f x)‖ := by
      have h2 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ ψ) (f x)) (1 : ℝ) (1 : ℝ)
      rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at h2
      simpa [Real.norm_eq_abs] using h2
    exact h1.trans hbψfx.2.2
  have hD1 : fderiv ℝ (fun y ↦ ψ (f y)) x = deriv ψ (f x) • fderiv ℝ f x :=
    ((hcψ.differentiable two_ne_zero (f x)).hasDerivAt.comp_hasFDerivAt x
      (hcf.differentiable two_ne_zero x).hasFDerivAt).fderiv
  refine ⟨?_, ?_, ?_⟩
  · calc |ψ (f x)| ≤ A * (1 + ‖f x‖) ^ k := hbψfx.1
      _ ≤ A * ((1 + K) ^ k * (1 + ‖x‖) ^ (k * m)) := mul_le_mul_of_nonneg_left hpowk hA
      _ = A * (1 + K) ^ k * 1 * ((1 + ‖x‖) ^ (k * m) * 1) := by ring
      _ ≤ A * (1 + K) ^ k * (1 + K) ^ 2 * ((1 + ‖x‖) ^ (k * m) * (1 + ‖x‖) ^ (2 * m)) := by
          gcongr
      _ = A * (1 + K) ^ (k + 2) * (1 + ‖x‖) ^ (k * m + 2 * m) := by
          rw [pow_add, pow_add]; ring
  · rw [hD1, norm_smul, Real.norm_eq_abs]
    calc |deriv ψ (f x)| * ‖fderiv ℝ f x‖
        ≤ (A * (1 + ‖f x‖) ^ k) * (K * (1 + ‖x‖) ^ m) :=
          mul_le_mul hderiv_ψ hbx.2.1 (norm_nonneg _) (by positivity)
      _ ≤ (A * ((1 + K) ^ k * (1 + ‖x‖) ^ (k * m))) * (K * (1 + ‖x‖) ^ m) := by gcongr
      _ = A * (1 + K) ^ k * K * ((1 + ‖x‖) ^ (k * m) * (1 + ‖x‖) ^ m) := by ring
      _ ≤ A * (1 + K) ^ k * (1 + K) ^ 2 * ((1 + ‖x‖) ^ (k * m) * (1 + ‖x‖) ^ (2 * m)) := by
          gcongr
      _ = A * (1 + K) ^ (k + 2) * (1 + ‖x‖) ^ (k * m + 2 * m) := by
          rw [pow_add, pow_add]; ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have h2 := TauCeti.fderiv_fderiv_scalar_comp_apply
      (hcψ.contDiffAt (x := f x)) (hcf.contDiffAt (x := x)) v w
    change |fderiv ℝ (fderiv ℝ (ψ ∘ f)) x v w| ≤ _
    rw [h2, smul_eq_mul, smul_eq_mul]
    have ht1 : |(fderiv ℝ f x v * fderiv ℝ f x w) * iteratedDeriv 2 ψ (f x)| ≤
        K ^ 2 * (1 + ‖x‖) ^ (2 * m) * (A * (1 + K) ^ k * (1 + ‖x‖) ^ (k * m)) * ‖v‖ * ‖w‖ := by
      have hv0 : |fderiv ℝ f x v| ≤ ‖fderiv ℝ f x‖ * ‖v‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) v
      have hv : |fderiv ℝ f x v| ≤ K * (1 + ‖x‖) ^ m * ‖v‖ :=
        hv0.trans (mul_le_mul_of_nonneg_right hbx.2.1 (norm_nonneg v))
      have hw0 : |fderiv ℝ f x w| ≤ ‖fderiv ℝ f x‖ * ‖w‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) w
      have hw : |fderiv ℝ f x w| ≤ K * (1 + ‖x‖) ^ m * ‖w‖ :=
        hw0.trans (mul_le_mul_of_nonneg_right hbx.2.1 (norm_nonneg w))
      rw [abs_mul, abs_mul]
      calc |fderiv ℝ f x v| * |fderiv ℝ f x w| * |iteratedDeriv 2 ψ (f x)|
          ≤ (K * (1 + ‖x‖) ^ m * ‖v‖) * (K * (1 + ‖x‖) ^ m * ‖w‖) *
              (A * ((1 + K) ^ k * (1 + ‖x‖) ^ (k * m))) := by
            refine mul_le_mul (mul_le_mul hv hw (abs_nonneg _) (by positivity))
              (hiter_ψ.trans (mul_le_mul_of_nonneg_left hpowk hA)) (abs_nonneg _) (by positivity)
        _ = K ^ 2 * (1 + ‖x‖) ^ (2 * m) * (A * (1 + K) ^ k * (1 + ‖x‖) ^ (k * m)) *
              ‖v‖ * ‖w‖ := by
            rw [two_mul, pow_add]; ring
    have ht2 : |fderiv ℝ (fderiv ℝ f) x v w * deriv ψ (f x)| ≤
        K * (1 + ‖x‖) ^ (2 * m) * (A * (1 + K) ^ k * (1 + ‖x‖) ^ (k * m)) * ‖v‖ * ‖w‖ := by
      have hvw : |fderiv ℝ (fderiv ℝ f) x v w| ≤ K * (1 + ‖x‖) ^ m * ‖v‖ * ‖w‖ := by
        have h0 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ f) x) v w
        rw [Real.norm_eq_abs] at h0
        exact h0.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbx.2.2 (norm_nonneg v)) (norm_nonneg w))
      rw [abs_mul]
      calc |fderiv ℝ (fderiv ℝ f) x v w| * |deriv ψ (f x)|
          ≤ (K * (1 + ‖x‖) ^ m * ‖v‖ * ‖w‖) * (A * ((1 + K) ^ k * (1 + ‖x‖) ^ (k * m))) := by
            refine mul_le_mul hvw (hderiv_ψ.trans (mul_le_mul_of_nonneg_left hpowk hA))
              (abs_nonneg _) (by positivity)
        _ ≤ (K * (1 + ‖x‖) ^ (2 * m) * ‖v‖ * ‖w‖) *
              (A * ((1 + K) ^ k * (1 + ‖x‖) ^ (k * m))) := by gcongr
        _ = K * (1 + ‖x‖) ^ (2 * m) * (A * (1 + K) ^ k * (1 + ‖x‖) ^ (k * m)) * ‖v‖ * ‖w‖ := by
            ring
    calc |(fderiv ℝ f x v * fderiv ℝ f x w) * iteratedDeriv 2 ψ (f x) +
          fderiv ℝ (fderiv ℝ f) x v w * deriv ψ (f x)|
        ≤ |(fderiv ℝ f x v * fderiv ℝ f x w) * iteratedDeriv 2 ψ (f x)| +
          |fderiv ℝ (fderiv ℝ f) x v w * deriv ψ (f x)| := abs_add_le _ _
      _ ≤ A * (1 + K) ^ k * (K ^ 2 + K) * (1 + ‖x‖) ^ (k * m + 2 * m) * ‖v‖ * ‖w‖ := by
          have hadd := add_le_add ht1 ht2
          rw [pow_add (1 + ‖x‖) (k * m) (2 * m)]
          linarith
      _ ≤ A * (1 + K) ^ k * (1 + K) ^ 2 * (1 + ‖x‖) ^ (k * m + 2 * m) * ‖v‖ * ‖w‖ := by gcongr
      _ = A * (1 + K) ^ (k + 2) * (1 + ‖x‖) ^ (k * m + 2 * m) * ‖v‖ * ‖w‖ := by
          rw [pow_add]; ring

/-- Helper constructing `PolyDerivBounded ψ` on `ℝ` from scalar derivative bounds. -/
theorem polyDerivBounded_of_iteratedDeriv {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) {K : ℝ} {m : ℕ}
    (hK : 0 ≤ K) (h0 : ∀ y, |ψ y| ≤ K * (1 + |y|) ^ m)
    (h1 : ∀ y, |deriv ψ y| ≤ K * (1 + |y|) ^ m)
    (h2 : ∀ y, |iteratedDeriv 2 ψ y| ≤ K * (1 + |y|) ^ m) :
    PolyDerivBounded ψ := by
  refine ⟨hψ, K, m, hK, fun y ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa [Real.norm_eq_abs] using h0 y
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderiv_eq_smul_deriv, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      mul_comm |v|]
    simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (h1 y) (abs_nonneg v)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |v| * |w| * |iteratedDeriv 2 ψ y|
        ≤ |v| * |w| * (K * (1 + |y|) ^ m) :=
          mul_le_mul_of_nonneg_left (h2 y) (by positivity)
      _ = K * (1 + ‖y‖) ^ m * |v| * |w| := by rw [Real.norm_eq_abs]; ring

end PolyDerivBoundedCore

section ScalarInstances

/-- `Real.tanh` satisfies `PolyDerivBounded` with constant (`m = 0`) derivative bounds. -/
theorem polyDerivBounded_tanh : PolyDerivBounded Real.tanh := by
  refine polyDerivBounded_of_iteratedDeriv Real.contDiff_tanh (K := 2) (m := 0) zero_le_two
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
  · simp only [pow_zero, mul_one]
    exact (abs_lt.mpr ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩).le.trans one_le_two
  · rw [Real.deriv_tanh]
    simp only [pow_zero, mul_one]
    have hcosh : 1 ≤ Real.cosh y ^ 2 := by
      have := Real.one_le_cosh y; nlinarith
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  · have hderiv_eq : deriv Real.tanh = fun x ↦ 1 - Real.tanh x ^ 2 :=
      funext fun x ↦ by rw [Real.deriv_tanh, Real.one_sub_tanh_sq]
    have hd2 : HasDerivAt (fun x ↦ 1 - Real.tanh x ^ 2)
        (-2 * Real.tanh y * (1 / Real.cosh y ^ 2)) y := by
      refine (((Real.hasDerivAt_tanh y).pow 2).const_sub 1).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have h2 : iteratedDeriv 2 Real.tanh y = -2 * Real.tanh y * (1 / Real.cosh y ^ 2) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, hd2.deriv]
    rw [h2]
    simp only [pow_zero, mul_one]
    have htanh : |Real.tanh y| ≤ 1 :=
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh y, Real.tanh_lt_one y⟩).le
    have hsech : |1 / Real.cosh y ^ 2| ≤ 1 := by
      have hcosh : 1 ≤ Real.cosh y ^ 2 := by
        have := Real.one_le_cosh y; nlinarith
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      linarith
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    calc 2 * |Real.tanh y| * |1 / Real.cosh y ^ 2|
        ≤ (2 * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left htanh zero_le_two)
          hsech (abs_nonneg _) (by norm_num)
      _ = 2 := by ring

/-- Smooth quadratic surrogate $(x^2 + \eta)^{1 + \varepsilon/2}$ for $|x|^{2 + \varepsilon}$. -/
noncomputable def skPowSurrogate (η ε x : ℝ) : ℝ :=
  (x ^ 2 + η) ^ (1 + ε / 2)

/-- Definitional unfolding of `Papers.arxiv_2102_10178.skPowSurrogate`. -/
theorem skPowSurrogate_def (η ε x : ℝ) :
    skPowSurrogate η ε x = (x ^ 2 + η) ^ (1 + ε / 2) := rfl

/-- `skPowSurrogate η ε x` is strictly positive whenever `0 < η`. -/
theorem skPowSurrogate_pos {η : ℝ} (hη : 0 < η) (ε x : ℝ) :
    0 < skPowSurrogate η ε x :=
  Real.rpow_pos_of_pos (by positivity) _

/-- At `x = 0`, `skPowSurrogate η ε 0 = η ^ (1 + ε / 2)`. -/
@[simp]
theorem skPowSurrogate_zero (η ε : ℝ) :
    skPowSurrogate η ε 0 = η ^ (1 + ε / 2) := by
  simp [skPowSurrogate_def]

/-- Pointwise domination $|x|^{2 + \varepsilon} \le (x^2 + \eta)^{1 + \varepsilon/2}$ for
$\eta > 0$ and $\varepsilon \ge 0$. -/
theorem abs_rpow_le_skPowSurrogate {η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε) (x : ℝ) :
    |x| ^ (2 + ε) ≤ skPowSurrogate η ε x := by
  have hexp : (2 : ℝ) * (1 + ε / 2) = 2 + ε := by ring
  have h1 : |x| ^ (2 + ε) = (|x| ^ (2 : ℝ)) ^ (1 + ε / 2) := by
    rw [← Real.rpow_mul (abs_nonneg x), hexp]
  have h2 : |x| ^ (2 : ℝ) = x ^ 2 := by
    rw [Real.rpow_two, sq_abs]
  rw [h1, h2, skPowSurrogate_def]
  exact Real.rpow_le_rpow (sq_nonneg x) (le_add_of_nonneg_right hη.le) (by positivity)

/-- For $\eta > 0$ and $0 \le \varepsilon \le 2$, `skPowSurrogate η ε` satisfies
`PolyDerivBounded`. -/
theorem polyDerivBounded_skPowSurrogate {η ε : ℝ} (hη : 0 < η) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    PolyDerivBounded (skPowSurrogate η ε) := by
  let p : ℝ := 1 + ε / 2
  have hp1 : 1 ≤ p := by dsimp [p]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; linarith
  have hcd : ContDiff ℝ 2 (skPowSurrogate η ε) :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (Real.contDiffAt_rpow_const_of_ne (by positivity : x ^ 2 + η ≠ 0)).comp x
        ((contDiffAt_id.pow 2).add contDiffAt_const)
  have hd1 (y : ℝ) :
      HasDerivAt (skPowSurrogate η ε) (2 * p * y * (y ^ 2 + η) ^ (p - 1)) y := by
    have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + η) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).add_const η
    have hpow := hbase.rpow_const (p := p) (Or.inl (by positivity))
    refine hpow.congr_deriv ?_
    ring
  have hderiv_fun : deriv (skPowSurrogate η ε) = fun y ↦ 2 * p * y * (y ^ 2 + η) ^ (p - 1) :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 (y : ℝ) :
      HasDerivAt (fun t ↦ 2 * p * t * (t ^ 2 + η) ^ (p - 1))
        (2 * p * (y ^ 2 + η) ^ (p - 1) +
          4 * p * (p - 1) * (y ^ 2 * (y ^ 2 + η) ^ (p - 2))) y := by
    have hA : HasDerivAt (fun t : ℝ ↦ 2 * p * t) (2 * p) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * p)
    have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + η) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).add_const η
    refine (hA.mul (hbase.rpow_const (p := p - 1) (Or.inl (by positivity)))).congr_deriv ?_
    have hsub : p - 1 - 1 = p - 2 := by ring
    rw [hsub]
    ring
  have hpow_sub (y : ℝ) : (y ^ 2 + η) ^ (p - 1) ≤ (1 + η) * (1 + |y|) ^ 2 := by
    have hu_pos : 0 < y ^ 2 + η := by positivity
    have hsub : (y ^ 2 + η) ^ (p - 1) ≤ 1 + (y ^ 2 + η) := by
      rcases le_or_gt (y ^ 2 + η) 1 with hle | hgt
      · exact (Real.rpow_le_one hu_pos.le hle (by linarith)).trans (by linarith)
      · have hle1 : (y ^ 2 + η) ^ (p - 1) ≤ (y ^ 2 + η) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
        rw [Real.rpow_one] at hle1
        linarith
    have hq : 1 + (y ^ 2 + η) ≤ (1 + η) * (1 + |y|) ^ 2 := by
      have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      rw [hsq]
      nlinarith [abs_nonneg y, sq_nonneg |y|]
    exact hsub.trans hq
  let K : ℝ := (2 * p + 4 * p * (p - 1) + 1) * (1 + η) ^ 2
  have hK : 0 ≤ K := by
    dsimp [K]
    have hpp : 0 ≤ 4 * p * (p - 1) := mul_nonneg (by positivity) (by linarith)
    positivity
  have h1K : (1 + η) ^ 2 ≤ K := by
    dsimp [K]
    have hpp : 0 ≤ 4 * p * (p - 1) := mul_nonneg (by positivity) (by linarith)
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h2K : 2 * p * (1 + η) ≤ K := by
    dsimp [K]
    have hpp : 0 ≤ 4 * p * (p - 1) := mul_nonneg (by positivity) (by linarith)
    have h1p : 2 * p ≤ 2 * p + 4 * p * (p - 1) + 1 := by linarith
    have h1eta : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    exact mul_le_mul h1p h1eta (by positivity) (by positivity)
  refine polyDerivBounded_of_iteratedDeriv hcd (K := K) (m := 4) hK
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
  · rw [skPowSurrogate_def, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have hdecomp : (y ^ 2 + η) ^ p = (y ^ 2 + η) ^ (1 : ℝ) * (y ^ 2 + η) ^ (p - 1) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [hdecomp, Real.rpow_one]
    have hbase_le : y ^ 2 + η ≤ (1 + η) * (1 + |y|) ^ 2 := by
      have hsq : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      rw [hsq]
      nlinarith [abs_nonneg y, sq_nonneg |y|]
    calc (y ^ 2 + η) * (y ^ 2 + η) ^ (p - 1)
        ≤ ((1 + η) * (1 + |y|) ^ 2) * ((1 + η) * (1 + |y|) ^ 2) :=
          mul_le_mul hbase_le (hpow_sub y) (by positivity) (by positivity)
      _ = (1 + η) ^ 2 * (1 + |y|) ^ 4 := by ring
      _ ≤ K * (1 + |y|) ^ 4 := by gcongr
  · rw [hderiv_fun, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * p),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < y ^ 2 + η) _)]
    have hy1 : |y| ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
    calc 2 * p * |y| * (y ^ 2 + η) ^ (p - 1)
        ≤ 2 * p * (1 + |y|) ^ 2 * ((1 + η) * (1 + |y|) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy1 (by positivity)) (hpow_sub y)
            (by positivity) (by positivity)
      _ = 2 * p * (1 + η) * (1 + |y|) ^ 4 := by ring
      _ ≤ K * (1 + |y|) ^ 4 := by gcongr
  · have hiter : iteratedDeriv 2 (skPowSurrogate η ε) y =
        2 * p * (y ^ 2 + η) ^ (p - 1) +
          4 * p * (p - 1) * (y ^ 2 * (y ^ 2 + η) ^ (p - 2)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun, (hd2 y).deriv]
    have hsplit : y ^ 2 * (y ^ 2 + η) ^ (p - 2) =
        (y ^ 2 / (y ^ 2 + η)) * (y ^ 2 + η) ^ (p - 1) := by
      have hu : 0 < y ^ 2 + η := by positivity
      have hsub : (y ^ 2 + η) ^ (p - 1) = (y ^ 2 + η) ^ (p - 2) * (y ^ 2 + η) := by
        calc (y ^ 2 + η) ^ (p - 1) = (y ^ 2 + η) ^ (p - 2 + 1) := by ring_nf
          _ = (y ^ 2 + η) ^ (p - 2) * (y ^ 2 + η) ^ (1 : ℝ) := Real.rpow_add hu _ _
          _ = (y ^ 2 + η) ^ (p - 2) * (y ^ 2 + η) := by rw [Real.rpow_one]
      rw [hsub]
      field_simp [hu.ne']
    have hfrac : y ^ 2 / (y ^ 2 + η) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hpp : 0 ≤ 4 * p * (p - 1) := mul_nonneg (by positivity) (by linarith)
    have hnn : 0 ≤ 2 * p * (y ^ 2 + η) ^ (p - 1) +
        4 * p * (p - 1) * (y ^ 2 * (y ^ 2 + η) ^ (p - 2)) := by positivity
    rw [hiter, abs_of_nonneg hnn, hsplit]
    have h1pow : (1 : ℝ) ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg y])
    have h1eta : 1 + η ≤ (1 + η) ^ 2 := by nlinarith
    have h1p4 : (1 + η) * (1 + |y|) ^ 2 ≤ (1 + η) ^ 2 * (1 + |y|) ^ 4 := by
      refine mul_le_mul h1eta ?_ (by positivity) (by positivity)
      calc (1 + |y|) ^ 2 = (1 + |y|) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (1 + |y|) ^ 2 * (1 + |y|) ^ 2 := mul_le_mul_of_nonneg_left h1pow (by positivity)
        _ = (1 + |y|) ^ 4 := by ring
    have h3K : (2 * p + 4 * p * (p - 1)) * (1 + η) ^ 2 ≤ K := by
      dsimp [K]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * p * (y ^ 2 + η) ^ (p - 1) +
          4 * p * (p - 1) * ((y ^ 2 / (y ^ 2 + η)) * (y ^ 2 + η) ^ (p - 1))
        ≤ 2 * p * (y ^ 2 + η) ^ (p - 1) + 4 * p * (p - 1) * (1 * (y ^ 2 + η) ^ (p - 1)) := by
          gcongr
      _ = (2 * p + 4 * p * (p - 1)) * (y ^ 2 + η) ^ (p - 1) := by ring
      _ ≤ (2 * p + 4 * p * (p - 1)) * ((1 + η) * (1 + |y|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hpow_sub y) (by positivity)
      _ ≤ (2 * p + 4 * p * (p - 1)) * ((1 + η) ^ 2 * (1 + |y|) ^ 4) :=
          mul_le_mul_of_nonneg_left h1p4 (by positivity)
      _ = (2 * p + 4 * p * (p - 1)) * (1 + η) ^ 2 * (1 + |y|) ^ 4 := by ring
      _ ≤ K * (1 + |y|) ^ 4 := by gcongr

end ScalarInstances

section SKMatrixAtomsAndObservables

/-- `skSymmetrize` packaged as a continuous linear operator on `Fin N → Fin N → ℝ` with
operator norm at most `1`. -/
noncomputable def skSymmetrizeCLM (N : ℕ) : (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
  LinearMap.mkContinuous
    { toFun := skSymmetrize
      map_add' := skSymmetrize_add
      map_smul' := fun c g ↦ skSymmetrize_smul c g }
    1 fun g ↦ by simpa using norm_skSymmetrize_le g

/-- Evaluating `skSymmetrizeCLM N g` gives `skSymmetrize g`. -/
@[simp]
theorem skSymmetrizeCLM_apply (N : ℕ) (g : Fin N → Fin N → ℝ) :
    skSymmetrizeCLM N g = skSymmetrize g := rfl

/-- `skZeroRow · i` packaged as a continuous linear operator on `Fin N → Fin N → ℝ` with
operator norm at most `1`. -/
noncomputable def skZeroRowCLM {N : ℕ} (i : Fin N) :
    (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ skZeroRow g i
      map_add' := fun g₁ g₂ ↦ by
        ext a b; simp only [skZeroRow_def, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c g ↦ by
        ext a b; simp only [skZeroRow_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun g ↦ by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun a ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun b ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, skZeroRow_def]
      split_ifs
      · simp
      · exact (norm_le_pi_norm (g a) b).trans (norm_le_pi_norm g a)

/-- Evaluating `skZeroRowCLM i g` gives `skZeroRow g i`. -/
@[simp]
theorem skZeroRowCLM_apply {N : ℕ} (i : Fin N) (g : Fin N → Fin N → ℝ) :
    skZeroRowCLM i g = skZeroRow g i := rfl

/-- `skBondUpdate · i k 0` packaged as a continuous linear operator on `Fin N → Fin N → ℝ` with
operator norm at most `1`. -/
noncomputable def skBondUpdateZeroCLM {N : ℕ} (i k : Fin N) :
    (Fin N → Fin N → ℝ) →L[ℝ] (Fin N → Fin N → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ skBondUpdate g i k 0
      map_add' := fun g₁ g₂ ↦ by
        ext a b; simp only [skBondUpdate_def, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c g ↦ by
        ext a b; simp only [skBondUpdate_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun g ↦ by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun a ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun b ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, skBondUpdate_def]
      split_ifs
      · simp
      · exact (norm_le_pi_norm (g a) b).trans (norm_le_pi_norm g a)

/-- Evaluating `skBondUpdateZeroCLM i k g` gives `skBondUpdate g i k 0`. -/
@[simp]
theorem skBondUpdateZeroCLM_apply {N : ℕ} (i k : Fin N) (g : Fin N → Fin N → ℝ) :
    skBondUpdateZeroCLM i k g = skBondUpdate g i k 0 := rfl

/-- Coordinate projection `g ↦ g a b` as a continuous linear functional. -/
noncomputable def skCoordCLM {N : ℕ} (a b : Fin N) : (Fin N → Fin N → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin N → ℝ) a)

/-- Evaluating `skCoordCLM a b g` gives `g a b`. -/
@[simp]
theorem skCoordCLM_apply {N : ℕ} (a b : Fin N) (g : Fin N → Fin N → ℝ) :
    skCoordCLM a b g = g a b := rfl

/-- Any single matrix entry `g ↦ g a b` satisfies `PolyDerivBounded`. -/
theorem polyDerivBounded_entry {N : ℕ} (a b : Fin N) :
    PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ g a b) :=
  polyDerivBounded_id.comp_clm (skCoordCLM a b)

private lemma hasDerivAt_skExpect_zero_line {N : ℕ} (g v : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) :
    HasDerivAt (fun s : ℝ ↦ skExpect (g + s • v) h A B τ f)
      (skExpect g h A B τ (fun σ ↦ f σ * skReducedHam v 0 A B σ) -
        skExpect g h A B τ f *
          skExpect g h A B τ (fun σ ↦ skReducedHam v 0 A B σ)) (0 : ℝ) := by
  simpa using hasDerivAt_skExpect_line g v h A B τ f 0

private lemma fderiv_skExpect_eq {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool)
    (f : (Fin N → Bool) → ℝ) (g v : Fin N → Fin N → ℝ) :
    fderiv ℝ (fun g' ↦ skExpect g' h A B τ f) g v =
      skExpect g h A B τ (fun σ ↦ f σ * skReducedHam v 0 A B σ) -
        skExpect g h A B τ f *
          skExpect g h A B τ (fun σ ↦ skReducedHam v 0 A B σ) := by
  have hcd : ContDiff ℝ 1 (fun g' ↦ skExpect g' h A B τ f) := contDiff_skExpect h A B τ f
  have hline : HasDerivAt (fun s : ℝ ↦ g + s • v) v (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
  have hfd : HasFDerivAt (fun g' ↦ skExpect g' h A B τ f)
      (fderiv ℝ (fun g' ↦ skExpect g' h A B τ f) (g + (0 : ℝ) • v)) (g + (0 : ℝ) • v) :=
    (hcd.differentiable one_ne_zero (g + (0 : ℝ) • v)).hasFDerivAt
  have hd1 := hfd.comp_hasDerivAt (0 : ℝ) hline
  have hd2 := hasDerivAt_skExpect_zero_line g v h A B τ f
  simpa using hd1.unique hd2

private lemma abs_fderiv_skExpect_le {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool)
    {f : (Fin N → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ σ, |f σ| ≤ M)
    (g v : Fin N → Fin N → ℝ) :
    |fderiv ℝ (fun g' ↦ skExpect g' h A B τ f) g v| ≤ 4 * M * (N : ℝ) ^ 2 * ‖v‖ := by
  rw [fderiv_skExpect_eq]
  have hLv (σ : Fin N → Bool) : |skReducedHam v 0 A B σ| ≤ 2 * (N : ℝ) ^ 2 * ‖v‖ := by
    simpa using abs_skReducedHam_le v 0 A B σ
  have h1 : |skExpect g h A B τ (fun σ ↦ f σ * skReducedHam v 0 A B σ)| ≤
      M * (2 * (N : ℝ) ^ 2 * ‖v‖) :=
    abs_skExpect_le g h A B τ fun σ _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (hf σ) (hLv σ) (abs_nonneg _) hM
  have h2 : |skExpect g h A B τ f| ≤ M := abs_skExpect_le g h A B τ fun σ _ ↦ hf σ
  have h3 : |skExpect g h A B τ (fun σ ↦ skReducedHam v 0 A B σ)| ≤ 2 * (N : ℝ) ^ 2 * ‖v‖ :=
    abs_skExpect_le g h A B τ fun σ _ ↦ hLv σ
  have hp : |skExpect g h A B τ f *
      skExpect g h A B τ (fun σ ↦ skReducedHam v 0 A B σ)| ≤ M * (2 * (N : ℝ) ^ 2 * ‖v‖) := by
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) hM
  have hsub := abs_sub (skExpect g h A B τ (fun σ ↦ f σ * skReducedHam v 0 A B σ))
    (skExpect g h A B τ f * skExpect g h A B τ (fun σ ↦ skReducedHam v 0 A B σ))
  linarith

/-- Any reduced SK Gibbs expectation `g ↦ skExpect g h A B τ f` satisfies `PolyDerivBounded`
with constant (`m = 0`) bounds. -/
theorem polyDerivBounded_skExpect {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool)
    (f : (Fin N → Bool) → ℝ) :
    PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ skExpect g h A B τ f) := by
  classical
  let M : ℝ := ∑ σ : Fin N → Bool, |f σ|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hf (σ : Fin N → Bool) : |f σ| ≤ M :=
    Finset.single_le_sum (f := fun σ' ↦ |f σ'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ σ)
  have hcd : ContDiff ℝ 2 (fun g ↦ skExpect g h A B τ f) := contDiff_skExpect h A B τ f
  let K : ℝ := M * (24 * (N : ℝ) ^ 4 + 4 * (N : ℝ) ^ 2 + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨hcd, K, 0, hK, fun g ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [pow_zero, mul_one]
    have h0 := abs_skExpect_le g h A B τ fun σ _ ↦ hf σ
    have hge : (1 : ℝ) ≤ 24 * (N : ℝ) ^ 4 + 4 * (N : ℝ) ^ 2 + 1 :=
      le_add_of_nonneg_left (by positivity)
    exact h0.trans (by dsimp [K]; exact le_mul_of_one_le_right hM hge)
  · simp only [pow_zero, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 := abs_fderiv_skExpect_le h A B τ hM hf g v
    have hle : 4 * M * (N : ℝ) ^ 2 ≤ K := by
      dsimp [K]
      rw [show M * (24 * (N : ℝ) ^ 4 + 4 * (N : ℝ) ^ 2 + 1) =
          4 * M * (N : ℝ) ^ 2 + M * (24 * (N : ℝ) ^ 4 + 1) by ring]
      exact le_add_of_nonneg_right (mul_nonneg hM (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
  · simp only [pow_zero, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg v)) fun w ↦ ?_
    let Lw : (Fin N → Bool) → ℝ := fun σ ↦ skReducedHam w 0 A B σ
    let Mw : ℝ := 2 * (N : ℝ) ^ 2 * ‖w‖
    have hMw : 0 ≤ Mw := by dsimp [Mw]; positivity
    have hLw (σ : Fin N → Bool) : |Lw σ| ≤ Mw := by
      simpa [Lw, Mw] using abs_skReducedHam_le w 0 A B σ
    let Φ₁ : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦ skExpect g' h A B τ (fun σ ↦ f σ * Lw σ)
    let Φ₂ : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦ skExpect g' h A B τ f
    let Φ₃ : (Fin N → Fin N → ℝ) → ℝ := fun g' ↦ skExpect g' h A B τ Lw
    have hΦ₁ : ContDiff ℝ 1 Φ₁ := contDiff_skExpect h A B τ _
    have hΦ₂ : ContDiff ℝ 1 Φ₂ := contDiff_skExpect h A B τ _
    have hΦ₃ : ContDiff ℝ 1 Φ₃ := contDiff_skExpect h A B τ _
    have hfn : (fun g' ↦ fderiv ℝ (fun g'' ↦ skExpect g'' h A B τ f) g' w) =
        fun g' ↦ Φ₁ g' - Φ₂ g' * Φ₃ g' :=
      funext fun g' ↦ fderiv_skExpect_eq h A B τ f g' w
    have hd_rhs : HasFDerivAt (fun g' ↦ Φ₁ g' - Φ₂ g' * Φ₃ g')
        (fderiv ℝ Φ₁ g - (Φ₂ g • fderiv ℝ Φ₃ g + Φ₃ g • fderiv ℝ Φ₂ g)) g :=
      ((hΦ₁.differentiable one_ne_zero g).hasFDerivAt).sub
        (((hΦ₂.differentiable one_ne_zero g).hasFDerivAt).mul
          ((hΦ₃.differentiable one_ne_zero g).hasFDerivAt))
    have hd_lhs := (hcd.contDiffAt (x := g)).hasFDerivAt_fderiv_apply le_rfl w
    rw [hfn] at hd_lhs
    have heq := hd_lhs.unique hd_rhs
    have happ := congrArg (fun T : (Fin N → Fin N → ℝ) →L[ℝ] ℝ ↦ T v) heq
    simp only [ContinuousLinearMap.flip_apply, sub_apply, add_apply, smul_apply,
      smul_eq_mul] at happ
    have hb1 : |fderiv ℝ Φ₁ g v| ≤ 4 * (M * Mw) * (N : ℝ) ^ 2 * ‖v‖ :=
      abs_fderiv_skExpect_le h A B τ (mul_nonneg hM hMw)
        (fun σ ↦ by rw [abs_mul]; exact mul_le_mul (hf σ) (hLw σ) (abs_nonneg _) hM) g v
    have hb2 : |fderiv ℝ Φ₂ g v| ≤ 4 * M * (N : ℝ) ^ 2 * ‖v‖ :=
      abs_fderiv_skExpect_le h A B τ hM hf g v
    have hb3 : |fderiv ℝ Φ₃ g v| ≤ 4 * Mw * (N : ℝ) ^ 2 * ‖v‖ :=
      abs_fderiv_skExpect_le h A B τ hMw hLw g v
    have hΦ₂_bd : |Φ₂ g| ≤ M := abs_skExpect_le g h A B τ fun σ _ ↦ hf σ
    have hΦ₃_bd : |Φ₃ g| ≤ Mw := abs_skExpect_le g h A B τ fun σ _ ↦ hLw σ
    have h23 : |Φ₂ g * fderiv ℝ Φ₃ g v| ≤ 8 * M * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      calc |Φ₂ g| * |fderiv ℝ Φ₃ g v|
          ≤ M * (4 * (2 * (N : ℝ) ^ 2 * ‖w‖) * (N : ℝ) ^ 2 * ‖v‖) :=
            mul_le_mul hΦ₂_bd hb3 (abs_nonneg _) hM
        _ = 8 * M * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by ring
    have h32 : |Φ₃ g * fderiv ℝ Φ₂ g v| ≤ 8 * M * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by
      rw [abs_mul]
      calc |Φ₃ g| * |fderiv ℝ Φ₂ g v|
          ≤ (2 * (N : ℝ) ^ 2 * ‖w‖) * (4 * M * (N : ℝ) ^ 2 * ‖v‖) :=
            mul_le_mul hΦ₃_bd hb2 (abs_nonneg _) hMw
        _ = 8 * M * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by ring
    have hb1' : |fderiv ℝ Φ₁ g v| ≤ 8 * M * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by
      refine hb1.trans_eq ?_; dsimp [Mw]; ring
    have hsum := abs_add_le (Φ₂ g * fderiv ℝ Φ₃ g v) (Φ₃ g * fderiv ℝ Φ₂ g v)
    have hsub := abs_sub (fderiv ℝ Φ₁ g v) (Φ₂ g * fderiv ℝ Φ₃ g v + Φ₃ g * fderiv ℝ Φ₂ g v)
    rw [Real.norm_eq_abs, happ]
    have h24 : 24 * M * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ ≤ K * ‖v‖ * ‖w‖ := by
      have hle : 24 * M * (N : ℝ) ^ 4 ≤ K := by
        dsimp [K]
        rw [show M * (24 * (N : ℝ) ^ 4 + 4 * (N : ℝ) ^ 2 + 1) =
            24 * M * (N : ℝ) ^ 4 + M * (4 * (N : ℝ) ^ 2 + 1) by ring]
        exact le_add_of_nonneg_right (mul_nonneg hM (by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
        (norm_nonneg w)
    linarith

/-- Any reduced magnetization `g ↦ skMag g h A B τ i` satisfies `PolyDerivBounded`. -/
theorem polyDerivBounded_skMag {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool)
    (i : Fin N) :
    PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ skMag g h A B τ i) := by
  simpa only [skMag_def] using polyDerivBounded_skExpect h A B τ _

/-- Any reduced two-point correlation `g ↦ skTwoPt g h A B τ i j` satisfies
`PolyDerivBounded`. -/
theorem polyDerivBounded_skTwoPt {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool)
    (i j : Fin N) :
    PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ skTwoPt g h A B τ i j) := by
  simp_rw [funext fun g ↦ skTwoPt_def g h A B τ i j]
  exact (polyDerivBounded_skExpect h A B τ _).sub
    ((polyDerivBounded_skMag h A B τ i).mul (polyDerivBounded_skMag h A B τ j))

/-- Any reduced three-point correlation `g ↦ skThreePt g h A B τ i j k` satisfies
`PolyDerivBounded`. -/
theorem polyDerivBounded_skThreePt {N : ℕ} (h : ℝ) (A B : Finset (Fin N)) (τ : Fin N → Bool)
    (i j k : Fin N) :
    PolyDerivBounded (fun g : Fin N → Fin N → ℝ ↦ skThreePt g h A B τ i j k) := by
  have hfn : (fun g : Fin N → Fin N → ℝ ↦ skThreePt g h A B τ i j k) = fun g ↦
      skExpect g h A B τ (fun σ ↦ isingSpin (σ i) * isingSpin (σ j) * isingSpin (σ k)) -
        skMag g h A B τ i * skTwoPt g h A B τ j k -
        skMag g h A B τ j * skTwoPt g h A B τ i k -
        skMag g h A B τ k * skTwoPt g h A B τ i j -
        skMag g h A B τ i * skMag g h A B τ j * skMag g h A B τ k := by
    ext g
    rw [skThreePt_def, skTwoPt_def, skTwoPt_def, skTwoPt_def]
    have hexp :
        (fun σ : Fin N → Bool ↦
          (isingSpin (σ i) - skMag g h A B τ i) *
          (isingSpin (σ j) - skMag g h A B τ j) *
          (isingSpin (σ k) - skMag g h A B τ k)) =
        fun σ ↦ isingSpin (σ i) * isingSpin (σ j) * isingSpin (σ k) -
          skMag g h A B τ i * (isingSpin (σ j) * isingSpin (σ k)) -
          skMag g h A B τ j * (isingSpin (σ i) * isingSpin (σ k)) -
          skMag g h A B τ k * (isingSpin (σ i) * isingSpin (σ j)) +
          skMag g h A B τ j * skMag g h A B τ k * isingSpin (σ i) +
          skMag g h A B τ i * skMag g h A B τ k * isingSpin (σ j) +
          skMag g h A B τ i * skMag g h A B τ j * isingSpin (σ k) -
          skMag g h A B τ i * skMag g h A B τ j * skMag g h A B τ k := by
      ext σ; ring
    rw [hexp, skExpect_sub, skExpect_add, skExpect_add, skExpect_add, skExpect_sub, skExpect_sub,
      skExpect_sub, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul, skExpect_smul,
      skExpect_smul, skExpect_const, ← skMag_def, ← skMag_def, ← skMag_def]
    ring
  rw [hfn]
  exact (((((polyDerivBounded_skExpect h A B τ _).sub
      ((polyDerivBounded_skMag h A B τ i).mul (polyDerivBounded_skTwoPt h A B τ j k))).sub
      ((polyDerivBounded_skMag h A B τ j).mul (polyDerivBounded_skTwoPt h A B τ i k))).sub
      ((polyDerivBounded_skMag h A B τ k).mul (polyDerivBounded_skTwoPt h A B τ i j))).sub
      (((polyDerivBounded_skMag h A B τ i).mul (polyDerivBounded_skMag h A B τ j)).mul
        (polyDerivBounded_skMag h A B τ k)))

/-- `skDelta` preserves `PolyDerivBounded`. -/
theorem polyDerivBounded_skDelta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (i : Fin N) {F : E → (Fin N → Bool) → ℝ}
    (hF : ∀ τ', PolyDerivBounded (fun x ↦ F x τ')) (τ : Fin N → Bool) :
    PolyDerivBounded (fun x ↦ skDelta i (F x) τ) := by
  simp_rw [funext fun x ↦ skDelta_def i (F x) τ]
  exact ((hF _).sub (hF _)).smul (1 / 2 : ℝ)

/-- `skEps` preserves `PolyDerivBounded`. -/
theorem polyDerivBounded_skEps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (i : Fin N) {F : E → (Fin N → Bool) → ℝ}
    (hF : ∀ τ', PolyDerivBounded (fun x ↦ F x τ')) (τ : Fin N → Bool) :
    PolyDerivBounded (fun x ↦ skEps i (F x) τ) := by
  simp_rw [funext fun x ↦ skEps_def i (F x) τ]
  exact ((hF _).add (hF _)).smul (1 / 2 : ℝ)

/-- For $i \notin A \cup B$, `g ↦ Real.artanh (skMag (skSymmetrize g) h A B τ i)` satisfies
`PolyDerivBounded` with linear-in-`‖g‖` value growth and constant first/second derivative
bounds. -/
theorem polyDerivBounded_artanh_skMag_symmetrize {N : ℕ} (h : ℝ)
    {A B : Finset (Fin N)} {i : Fin N} (hiA : i ∉ A) (hiB : i ∉ B) (τ : Fin N → Bool) :
    PolyDerivBounded
      (fun g : Fin N → Fin N → ℝ ↦ Real.artanh (skMag (skSymmetrize g) h A B τ i)) := by
  let S := skSymmetrizeCLM N
  let Φ : (Fin N → Fin N → ℝ) → ℝ := fun g ↦ Real.artanh (skMag (S g) h A B τ i)
  have hcd : ContDiff ℝ 2 Φ :=
    (contDiff_artanh_skMag h hiA hiB τ).comp S.contDiff
  have hderiv_eq (g v : Fin N → Fin N → ℝ) :
      fderiv ℝ Φ g v = skDelta i (fun τ' ↦ skExpect (S g) h (insert i A) B τ'
        (fun σ ↦ skReducedHam (S v) 0 A B σ)) τ := by
    let Lv : (Fin N → Bool) → ℝ := fun σ ↦ skReducedHam (S v) 0 A B σ
    have hSline (s : ℝ) : S (g + s • v) = S g + s • S v := by
      rw [map_add, map_smul]
    have hmag_line :
        HasDerivAt (fun s : ℝ ↦ skMag (S (g + s • v)) h A B τ i)
          ((1 - (skMag (S g) h A B τ i) ^ 2) *
            skDelta i (fun τ' ↦ skExpect (S g) h (insert i A) B τ' Lv) τ) (0 : ℝ) := by
      simp_rw [hSline, skMag_def]
      refine (hasDerivAt_skExpect_zero_line (S g) (S v) h A B τ _).congr_deriv ?_
      have hsub :
          skExpect (S g) h A B τ (fun σ ↦ isingSpin (σ i) * Lv σ) -
            skExpect (S g) h A B τ (fun σ ↦ isingSpin (σ i)) * skExpect (S g) h A B τ Lv =
          skExpect (S g) h A B τ (fun σ ↦ (isingSpin (σ i) - skMag (S g) h A B τ i) * Lv σ) := by
        have hexp :
            (fun σ : Fin N → Bool ↦ (isingSpin (σ i) - skMag (S g) h A B τ i) * Lv σ) =
            fun σ ↦ isingSpin (σ i) * Lv σ - skMag (S g) h A B τ i * Lv σ := by
          ext σ; ring
        rw [hexp, skExpect_sub, skExpect_smul, ← skMag_def]
      rw [hsub]
      exact skExpect_centered_mul_eq (skSymmetrize_symm g) h hiA hiB τ Lv
    have hlt1 : |skMag (S (g + (0 : ℝ) • v)) h A B τ i| < 1 := by
      simpa only [zero_smul, add_zero] using abs_skMag_lt_one (S g) h hiA hiB τ
    have hne : 1 - (skMag (S g) h A B τ i) ^ 2 ≠ 0 := by
      have := abs_lt.mp (abs_skMag_lt_one (S g) h hiA hiB τ); nlinarith
    have hartanh_line : HasDerivAt (fun s : ℝ ↦ Φ (g + s • v))
        (skDelta i (fun τ' ↦ skExpect (S g) h (insert i A) B τ' Lv) τ) (0 : ℝ) := by
      refine (hmag_line.artanh (Set.mem_Ioo.mpr (abs_lt.mp hlt1))).congr_deriv ?_
      simp only [zero_smul, add_zero]
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hline : HasDerivAt (fun s : ℝ ↦ g + s • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
    have hfd : HasFDerivAt Φ (fderiv ℝ Φ (g + (0 : ℝ) • v)) (g + (0 : ℝ) • v) :=
      (hcd.differentiable two_ne_zero (g + (0 : ℝ) • v)).hasFDerivAt
    have hfderiv_line := hfd.comp_hasDerivAt (0 : ℝ) hline
    simpa using hfderiv_line.unique hartanh_line
  let K : ℝ := (N : ℝ) * |h| + 8 * (N : ℝ) ^ 4 + 2 * (N : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨hcd, K, 1, hK, fun g ↦ ⟨?_, ?_, ?_⟩⟩
  · simp only [pow_one]
    have h0 : |Φ g| ≤ (N : ℝ) * |h| + 2 * (N : ℝ) ^ 2 * ‖S g‖ :=
      abs_artanh_skMag_le (S g) h hiA hiB τ
    have hSg : ‖S g‖ ≤ ‖g‖ := norm_skSymmetrize_le g
    have h1g : (1 : ℝ) ≤ 1 + ‖g‖ := le_add_of_nonneg_right (norm_nonneg g)
    have h0g : ‖g‖ ≤ 1 + ‖g‖ := le_add_of_nonneg_left zero_le_one
    have h1 : (N : ℝ) * |h| + 2 * (N : ℝ) ^ 2 * ‖g‖ ≤ K * (1 + ‖g‖) := by
      calc (N : ℝ) * |h| + 2 * (N : ℝ) ^ 2 * ‖g‖
          ≤ (N : ℝ) * |h| * (1 + ‖g‖) + 2 * (N : ℝ) ^ 2 * (1 + ‖g‖) :=
            add_le_add (le_mul_of_one_le_right (by positivity) h1g)
              (mul_le_mul_of_nonneg_left h0g (by positivity))
        _ = ((N : ℝ) * |h| + 2 * (N : ℝ) ^ 2) * (1 + ‖g‖) := by ring
        _ ≤ K * (1 + ‖g‖) := by
            have hleK : (N : ℝ) * |h| + 2 * (N : ℝ) ^ 2 ≤ K := by
              dsimp [K]; linarith [(by positivity : (0 : ℝ) ≤ 8 * (N : ℝ) ^ 4)]
            exact mul_le_mul_of_nonneg_right hleK (by positivity)
    exact h0.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left hSg (by positivity)) _).trans h1)
  · simp only [pow_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [Real.norm_eq_abs]
    change |fderiv ℝ Φ g v| ≤ _
    rw [hderiv_eq]
    have hLv (σ : Fin N → Bool) : |skReducedHam (S v) 0 A B σ| ≤ 2 * (N : ℝ) ^ 2 * ‖v‖ := by
      have h0 : |skReducedHam (S v) 0 A B σ| ≤ 2 * (N : ℝ) ^ 2 * ‖S v‖ := by
        simpa using abs_skReducedHam_le (S v) 0 A B σ
      exact h0.trans (mul_le_mul_of_nonneg_left (norm_skSymmetrize_le v) (by positivity))
    have hbd1 : |skDelta i (fun τ' ↦ skExpect (S g) h (insert i A) B τ'
        (fun σ ↦ skReducedHam (S v) 0 A B σ)) τ| ≤ 2 * (N : ℝ) ^ 2 * ‖v‖ :=
      abs_skDelta_le i τ
        (abs_skExpect_le (S g) h (insert i A) B _ fun σ _ ↦ hLv σ)
        (abs_skExpect_le (S g) h (insert i A) B _ fun σ _ ↦ hLv σ)
    have h1g : (1 : ℝ) ≤ 1 + ‖g‖ := le_add_of_nonneg_right (norm_nonneg g)
    have h2K : 2 * (N : ℝ) ^ 2 ≤ K := by
      dsimp [K]; exact le_add_of_nonneg_left (by positivity)
    have h1 : 2 * (N : ℝ) ^ 2 ≤ K * (1 + ‖g‖) := h2K.trans (le_mul_of_one_le_right hK h1g)
    exact hbd1.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
  · simp only [pow_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    let Lw : (Fin N → Bool) → ℝ := fun σ ↦ skReducedHam (S w) 0 A B σ
    let Mw : ℝ := 2 * (N : ℝ) ^ 2 * ‖w‖
    have hMw : 0 ≤ Mw := by dsimp [Mw]; positivity
    have hLw (σ : Fin N → Bool) : |Lw σ| ≤ Mw := by
      have h0 : |skReducedHam (S w) 0 A B σ| ≤ 2 * (N : ℝ) ^ 2 * ‖S w‖ := by
        simpa using abs_skReducedHam_le (S w) 0 A B σ
      exact h0.trans (mul_le_mul_of_nonneg_left (norm_skSymmetrize_le w) (by positivity))
    let τp := Function.update τ i true
    let τm := Function.update τ i false
    let Ψp : (Fin N → Fin N → ℝ) → ℝ := fun g₀ ↦ skExpect g₀ h (insert i A) B τp Lw
    let Ψm : (Fin N → Fin N → ℝ) → ℝ := fun g₀ ↦ skExpect g₀ h (insert i A) B τm Lw
    have hΨp : ContDiff ℝ 1 Ψp := contDiff_skExpect h (insert i A) B τp Lw
    have hΨm : ContDiff ℝ 1 Ψm := contDiff_skExpect h (insert i A) B τm Lw
    have hfn : (fun g' ↦ fderiv ℝ Φ g' w) =
        fun g' ↦ (1 / 2 : ℝ) * (Ψp (S g') - Ψm (S g')) := by
      ext g'; rw [hderiv_eq, skDelta_def]
    have hd_rhs : HasFDerivAt (fun g' ↦ (1 / 2 : ℝ) * (Ψp (S g') - Ψm (S g')))
        ((1 / 2 : ℝ) • ((fderiv ℝ Ψp (S g)).comp S - (fderiv ℝ Ψm (S g)).comp S)) g :=
      (((hΨp.differentiable one_ne_zero (S g)).hasFDerivAt.comp g S.hasFDerivAt).sub
        ((hΨm.differentiable one_ne_zero (S g)).hasFDerivAt.comp g S.hasFDerivAt)).const_mul _
    have hd_lhs := (hcd.contDiffAt (x := g)).hasFDerivAt_fderiv_apply le_rfl w
    rw [hfn] at hd_lhs
    have heq := hd_lhs.unique hd_rhs
    have happ := congrArg (fun T : (Fin N → Fin N → ℝ) →L[ℝ] ℝ ↦ T v) heq
    simp only [ContinuousLinearMap.flip_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul] at happ
    have hbp : |fderiv ℝ Ψp (S g) (S v)| ≤ 8 * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by
      have h0 := abs_fderiv_skExpect_le h (insert i A) B τp hMw hLw (S g) (S v)
      have hSv : ‖S v‖ ≤ ‖v‖ := norm_skSymmetrize_le v
      calc |fderiv ℝ Ψp (S g) (S v)|
          ≤ 4 * Mw * (N : ℝ) ^ 2 * ‖S v‖ := h0
        _ ≤ 4 * (2 * (N : ℝ) ^ 2 * ‖w‖) * (N : ℝ) ^ 2 * ‖v‖ := by gcongr
        _ = 8 * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by ring
    have hbm : |fderiv ℝ Ψm (S g) (S v)| ≤ 8 * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by
      have h0 := abs_fderiv_skExpect_le h (insert i A) B τm hMw hLw (S g) (S v)
      have hSv : ‖S v‖ ≤ ‖v‖ := norm_skSymmetrize_le v
      calc |fderiv ℝ Ψm (S g) (S v)|
          ≤ 4 * Mw * (N : ℝ) ^ 2 * ‖S v‖ := h0
        _ ≤ 4 * (2 * (N : ℝ) ^ 2 * ‖w‖) * (N : ℝ) ^ 2 * ‖v‖ := by gcongr
        _ = 8 * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by ring
    have hbd2 : |fderiv ℝ (fderiv ℝ Φ) g v w| ≤ 8 * (N : ℝ) ^ 4 * ‖v‖ * ‖w‖ := by
      rw [happ, abs_mul, abs_of_nonneg (by positivity)]
      linarith [abs_sub (fderiv ℝ Ψp (S g) (S v)) (fderiv ℝ Ψm (S g) (S v))]
    have h1g : (1 : ℝ) ≤ 1 + ‖g‖ := le_add_of_nonneg_right (norm_nonneg g)
    have h8K : 8 * (N : ℝ) ^ 4 ≤ K := by
      dsimp [K]
      linarith
        [(by positivity : (0 : ℝ) ≤ (N : ℝ) * |h|), (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2)]
    have hle : 8 * (N : ℝ) ^ 4 ≤ K * (1 + ‖g‖) := h8K.trans (le_mul_of_one_le_right hK h1g)
    rw [Real.norm_eq_abs]
    exact hbd2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (norm_nonneg v)) (norm_nonneg w))

end SKMatrixAtomsAndObservables

section GaussianBridges

/-- Any observable `Φ` satisfying `PolyDerivBounded` is integrable under `skStdMeasure N`
when composed with `skScaledMatrix s`. -/
theorem integrable_comp_skScaledMatrix_of_polyDerivBounded {N : ℕ} (s : SKBond N → ℝ)
    {Φ : (Fin N → Fin N → ℝ) → ℝ} (hΦ : PolyDerivBounded Φ) :
    Integrable (fun w ↦ Φ (skScaledMatrix s w)) (skStdMeasure N) := by
  rcases hΦ with ⟨hcd, K, m, hK, hbd⟩
  let C_s : ℝ := ∑ e : SKBond N, |√(s e / N)|
  have hCs_nonneg : 0 ≤ C_s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnorm (w : SKBond N → ℝ) : ‖skScaledMatrix s w‖ ≤ C_s * ‖w‖ := by
    rw [skScaledMatrix_def]
    refine (norm_skSymMatrix_le _).trans ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCs_nonneg (norm_nonneg w))).2 fun e ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have he : |√(s e / N)| ≤ C_s :=
      Finset.single_le_sum (f := fun e' ↦ |√(s e' / N)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ e)
    exact mul_le_mul he (norm_le_pi_norm w e) (abs_nonneg _) hCs_nonneg
  refine integrable_of_abs_le_const_add_norm_pow
    ((hcd.continuous.comp (continuous_skScaledMatrix s)).measurable.aestronglyMeasurable)
    (K * (1 + C_s) ^ m) m fun w ↦ ?_
  have h1 : 1 + ‖skScaledMatrix s w‖ ≤ (1 + C_s) * (1 + ‖w‖) := by
    have := hnorm w; nlinarith [norm_nonneg w]
  calc |Φ (skScaledMatrix s w)| ≤ K * (1 + ‖skScaledMatrix s w‖) ^ m := (hbd _).1
    _ ≤ K * ((1 + C_s) * (1 + ‖w‖)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) hK
    _ = K * (1 + C_s) ^ m * (1 + ‖w‖) ^ m := by rw [mul_pow]; ring

/-- Row-wise Gaussian interpolation derivative identity for any `PolyDerivBounded` observable. -/
theorem integral_skRowScaledMatrix_hasDerivAt_of_polyDerivBounded {N : ℕ} (i : Fin N)
    {s : SKBond N → ℝ} (hs : ∀ e, 0 ≤ s e) {Φ : (Fin N → Fin N → ℝ) → ℝ}
    (hΦ : PolyDerivBounded Φ) (r : ℝ) :
    HasDerivAt (fun r' ↦ ∫ w, Φ (skRowScaledMatrix i s r' w) ∂skStdMeasure N)
      (r * ∑ k ∈ Finset.univ.erase i, (skSymMatrix s i k / N) *
        ∫ w, deriv (deriv (fun y ↦ Φ (skBondUpdate (skRowScaledMatrix i s r w) i k y)))
          (skRowScaledMatrix i s r w i k) ∂skStdMeasure N) r :=
  integral_skRowScaledMatrix_hasDerivAt i hs hΦ.1 hΦ.2 r

/-- Stein Gaussian integration by parts for `skScaledMatrix s w i k * F (skScaledMatrix s w)`
whenever `F` satisfies `PolyDerivBounded`. -/
theorem integral_skScaledMatrix_entry_mul_of_polyDerivBounded {N : ℕ} {s : SKBond N → ℝ}
    (hs : ∀ e, 0 ≤ s e) {i k : Fin N} (hik : k ≠ i) {F : (Fin N → Fin N → ℝ) → ℝ}
    (hF : PolyDerivBounded F) :
    ∫ w, skScaledMatrix s w i k * F (skScaledMatrix s w) ∂skStdMeasure N =
      (skSymMatrix s i k / N) *
        ∫ w, deriv (fun y ↦ F (skBondUpdate (skScaledMatrix s w) i k y))
          (skScaledMatrix s w i k) ∂skStdMeasure N := by
  have hmul : Integrable (fun w ↦ skScaledMatrix s w i k * F (skScaledMatrix s w))
      (skStdMeasure N) :=
    integrable_comp_skScaledMatrix_of_polyDerivBounded s ((polyDerivBounded_entry i k).mul hF)
  let e : SKBond N := skBondOfNe hik
  have hderiv_eq (w : SKBond N → ℝ) :
      deriv (fun y ↦ F (skBondUpdate (skScaledMatrix s w) i k y)) (skScaledMatrix s w i k) =
        fderiv ℝ F (skScaledMatrix s w) (skBasisSym e) := by
    let g := skScaledMatrix s w
    let u : SKBond N → ℝ := fun e' ↦ √(s e' / N) * w e'
    have hg_eq : g = skSymMatrix u := rfl
    have hline (y : ℝ) : skBondUpdate g i k y = (g - g i k • skBasisSym e) + y • skBasisSym e := by
      have h1 := skBondUpdate_skSymMatrix_eq_add_smul u e (y - u e)
      rw [← hg_eq, skBondUpdate_skBondOfNe, ← skSymMatrix_skBondOfNe u hik, ← hg_eq] at h1
      have hadd : g i k + (y - g i k) = y := by ring
      rw [hadd] at h1
      rw [h1, sub_smul]
      abel
    have hline_d : HasDerivAt (fun y : ℝ ↦ skBondUpdate g i k y) (skBasisSym e) (g i k) := by
      simp_rw [hline]
      simpa using ((hasDerivAt_id (g i k)).smul_const (skBasisSym e)).const_add
        (g - g i k • skBasisSym e)
    have hfd : HasFDerivAt F (fderiv ℝ F (skBondUpdate g i k (g i k)))
        (skBondUpdate g i k (g i k)) :=
      (hF.1.differentiable two_ne_zero (skBondUpdate g i k (g i k))).hasFDerivAt
    have hd := (hfd.comp_hasDerivAt (g i k) hline_d).deriv
    rwa [skBondUpdate_apply_self (skScaledMatrix_symm s w) i k] at hd
  have hF1 : ContDiff ℝ 1 F := hF.contDiff_one
  rcases hF with ⟨hcd, K, m, hK, hbd⟩
  let C_s : ℝ := ∑ e' : SKBond N, |√(s e' / N)|
  have hCs_nonneg : 0 ≤ C_s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnorm (w : SKBond N → ℝ) : ‖skScaledMatrix s w‖ ≤ C_s * ‖w‖ := by
    rw [skScaledMatrix_def]
    refine (norm_skSymMatrix_le _).trans ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCs_nonneg (norm_nonneg w))).2 fun e' ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have he : |√(s e' / N)| ≤ C_s :=
      Finset.single_le_sum (f := fun e'' ↦ |√(s e'' / N)|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ e')
    exact mul_le_mul he (norm_le_pi_norm w e') (abs_nonneg _) hCs_nonneg
  have hderiv_int : Integrable (fun w ↦
      deriv (fun y ↦ F (skBondUpdate (skScaledMatrix s w) i k y)) (skScaledMatrix s w i k))
      (skStdMeasure N) := by
    simp_rw [hderiv_eq]
    have hcont : Continuous (fun w ↦ fderiv ℝ F (skScaledMatrix s w) (skBasisSym e)) :=
      ((hcd.continuous_fderiv two_ne_zero).comp (continuous_skScaledMatrix s)).clm_apply
        continuous_const
    refine integrable_of_abs_le_const_add_norm_pow
      hcont.measurable.aestronglyMeasurable
      (K * (1 + C_s) ^ m * ‖skBasisSym e‖) m fun w ↦ ?_
    have h1 : 1 + ‖skScaledMatrix s w‖ ≤ (1 + C_s) * (1 + ‖w‖) := by
      have := hnorm w; nlinarith [norm_nonneg w]
    have hDf : |fderiv ℝ F (skScaledMatrix s w) (skBasisSym e)| ≤
        ‖fderiv ℝ F (skScaledMatrix s w)‖ * ‖skBasisSym e‖ := by
      simpa [Real.norm_eq_abs] using
        ContinuousLinearMap.le_opNorm (fderiv ℝ F (skScaledMatrix s w)) (skBasisSym e)
    calc |fderiv ℝ F (skScaledMatrix s w) (skBasisSym e)|
        ≤ (K * (1 + ‖skScaledMatrix s w‖) ^ m) * ‖skBasisSym e‖ :=
          hDf.trans (mul_le_mul_of_nonneg_right (hbd _).2.1 (norm_nonneg _))
      _ ≤ (K * ((1 + C_s) * (1 + ‖w‖)) ^ m) * ‖skBasisSym e‖ := by gcongr
      _ = K * (1 + C_s) ^ m * ‖skBasisSym e‖ * (1 + ‖w‖) ^ m := by rw [mul_pow]; ring
  exact integral_skScaledMatrix_entry_mul hs hik hF1 hmul hderiv_int

end GaussianBridges

end Papers.arxiv_2102_10178
