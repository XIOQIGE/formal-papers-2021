module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Kogan, Ariel Sapir, Luba Sapir, Eytan
   Sapir, Amir Sapir, "Iterative process of order 2 without inverting the derivative",
   arXiv:2105.05740, https://arxiv.org/abs/2105.05740. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# The Newton–Kantorovich Theorem in Real Banach Spaces

Unconditional formalization under standard Lean axioms of the Newton–Kantorovich theorem for
twice Fréchet-differentiable operators between real Banach spaces, corresponding to Section 2.2
of Kogan, Sapir, Sapir, Sapir, and Sapir (arXiv:2105.05740).

## Main declarations

- **Kantorovich domain radius**: `nkRadius`, `nkRadius_def`, `nkRadius_zero`, `nkRadius_eq_of_pos`,
  `nkRadius_nonneg`, `nkRadius_le_two_mul`, and the telescoping identity `nkRadius_step`.
- **Newton–Kantorovich iteration**: `newtonKantorovichStep` (aliasing `TauCeti.newtonStep`) and
  `newtonKantorovichIter` (aliasing `TauCeti.newtonIter`).
- **Banach perturbation and Kantorovich scalar majorizing recurrence**: `banachPerturbation`,
  `nkSeq`, `nkSeq_h_le`, `nkSeq_h_le_half`, `nkSeq_eta_le`, and `nkRadius_nkSeq_eq_add_succ`.
- **Main theorems and joint-hypothesis witness**: `newtonKantorovich`, `newtonKantorovich_self`,
  and `newtonKantorovich_witness`.

## Source correspondence

- `IterativeProcessWithoutInverting_-_KoganSapir.tex`
  (Section 2.2):
  - Domain radius `N(h₀) η₀`: `nkRadius`, `nkRadius_zero`, `nkRadius_eq_of_pos`.
  - Newton–Kantorovich existence, convergence, and error estimate: `newtonKantorovich` and
    `newtonKantorovich_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_05740

open Filter Metric
open scoped NNReal Topology

/-! ### 1. Kantorovich Domain Radius -/

section Radius

/-- Kantorovich domain radius `N(h₀) η₀ = 2 η₀ / (1 + √(1 - 2 h₀))`, extending
`((1 - √(1 - 2 h₀)) / h₀) η₀` continuously to `h₀ = 0` with value `η₀`. -/
noncomputable def nkRadius (h₀ η₀ : ℝ) : ℝ :=
  2 * η₀ / (1 + Real.sqrt (1 - 2 * h₀))

theorem nkRadius_def (h₀ η₀ : ℝ) :
    nkRadius h₀ η₀ = 2 * η₀ / (1 + Real.sqrt (1 - 2 * h₀)) := rfl

@[simp, grind =]
theorem nkRadius_zero (η₀ : ℝ) : nkRadius 0 η₀ = η₀ := by
  simp [nkRadius_def]
  ring

/-- Equivalence with the classical quotient formula `((1 - √(1 - 2 h₀)) / h₀) * η₀` when
`0 < h₀ ≤ 1 / 2`. -/
theorem nkRadius_eq_of_pos {h₀ η₀ : ℝ} (hh₀ : 0 < h₀) (hle : h₀ ≤ 1 / 2) :
    nkRadius h₀ η₀ = ((1 - Real.sqrt (1 - 2 * h₀)) / h₀) * η₀ := by
  have h12 : 0 ≤ 1 - 2 * h₀ := by linarith
  have hsq : (Real.sqrt (1 - 2 * h₀)) ^ 2 = 1 - 2 * h₀ := Real.sq_sqrt h12
  have hden : 0 < 1 + Real.sqrt (1 - 2 * h₀) := by
    linarith [Real.sqrt_nonneg (1 - 2 * h₀)]
  rw [nkRadius_def]
  field_simp [hden.ne', hh₀.ne']
  calc
    2 * η₀ * h₀ = η₀ * (1 - (Real.sqrt (1 - 2 * h₀)) ^ 2) := by rw [hsq]; ring
    _ = η₀ * (1 + Real.sqrt (1 - 2 * h₀)) * (1 - Real.sqrt (1 - 2 * h₀)) := by ring

theorem nkRadius_nonneg {h₀ η₀ : ℝ} (hh₀ : h₀ ≤ 1 / 2) (hη₀ : 0 ≤ η₀) :
    0 ≤ nkRadius h₀ η₀ := by
  by_cases h0 : 0 < h₀
  · rw [nkRadius_eq_of_pos h0 hh₀]
    have hsqrt_le : Real.sqrt (1 - 2 * h₀) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    exact mul_nonneg (div_nonneg (by linarith) h0.le) hη₀
  · rw [nkRadius_def]
    have hden : 0 < 1 + Real.sqrt (1 - 2 * h₀) := by
      linarith [Real.sqrt_nonneg (1 - 2 * h₀)]
    exact div_nonneg (by linarith) hden.le

theorem nkRadius_le_two_mul {h₀ η₀ : ℝ} (hh₀ : h₀ ≤ 1 / 2) (hη₀ : 0 ≤ η₀) :
    nkRadius h₀ η₀ ≤ 2 * η₀ := by
  by_cases h0 : 0 < h₀
  · rw [nkRadius_eq_of_pos h0 hh₀]
    have hsq_le : (1 - 2 * h₀) ^ 2 ≤ 1 - 2 * h₀ := by nlinarith
    have hle_sqrt : 1 - 2 * h₀ ≤ Real.sqrt (1 - 2 * h₀) := Real.le_sqrt_of_sq_le hsq_le
    have hdiv : (1 - Real.sqrt (1 - 2 * h₀)) / h₀ ≤ 2 := by
      rw [div_le_iff₀ h0]
      linarith
    exact mul_le_mul_of_nonneg_right hdiv hη₀
  · rw [nkRadius_def]
    have hs : 1 ≤ 1 + Real.sqrt (1 - 2 * h₀) :=
      le_add_of_nonneg_right (Real.sqrt_nonneg _)
    exact div_le_self (by linarith) hs

/-- Exact telescoping step identity for `nkRadius` under the Kantorovich recurrence step. -/
theorem nkRadius_step {h η : ℝ} (hh : h ≤ 1 / 2) :
    nkRadius h η =
      η + nkRadius (h ^ 2 / (2 * (1 - h) ^ 2)) (h * η / (2 * (1 - h))) := by
  have hs0 : 0 ≤ Real.sqrt (1 - 2 * h) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (1 - 2 * h)) ^ 2 = 1 - 2 * h := Real.sq_sqrt (by linarith)
  have h1h : 0 < 1 - h := by linarith
  have hrad : 1 - 2 * (h ^ 2 / (2 * (1 - h) ^ 2)) =
      (Real.sqrt (1 - 2 * h) / (1 - h)) ^ 2 := by
    field_simp [h1h.ne']
    rw [hsq]
    ring
  have hsqrt : Real.sqrt (1 - 2 * (h ^ 2 / (2 * (1 - h) ^ 2))) =
      Real.sqrt (1 - 2 * h) / (1 - h) := by
    rw [hrad, Real.sqrt_sq (div_nonneg hs0 h1h.le)]
  have hden1 : 0 < 1 + Real.sqrt (1 - 2 * h) := by linarith
  have hden2 : 0 < 1 + Real.sqrt (1 - 2 * h) / (1 - h) := by
    have : 0 ≤ Real.sqrt (1 - 2 * h) / (1 - h) := div_nonneg hs0 h1h.le
    linarith
  rw [nkRadius_def, nkRadius_def, hsqrt]
  field_simp [hden1.ne', h1h.ne', hden2.ne']
  generalize Real.sqrt (1 - 2 * h) = s at hsq ⊢
  rw [show h = (1 - s ^ 2) / 2 by linarith]
  ring

end Radius

/-! ### 2. Canonical Continuous Linear Inverse and Newton–Kantorovich Iteration -/

section Iteration

noncomputable abbrev _root_.TauCeti.newtonStep {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) : E :=
  PaperLib.Optimization.newtonStep f x

noncomputable abbrev _root_.TauCeti.newtonIter {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ : E) (k : ℕ) : E :=
  PaperLib.Optimization.newtonIter f x₀ k

/-- Single Newton–Kantorovich step `x ↦ x - (P'(x))⁻¹ P(x)`. -/
noncomputable abbrev newtonKantorovichStep {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X → Y) (x : X) : X :=
  TauCeti.newtonStep P x

/-- Newton–Kantorovich iterate sequence `xₙ` starting at `x₀`. -/
noncomputable abbrev newtonKantorovichIter {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P : X → Y) (x₀ : X) (n : ℕ) : X :=
  TauCeti.newtonIter P x₀ n

private lemma fderiv_inverse_eq_of_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : X → Y} {x : X} {U : Y →L[ℝ] X}
    (hU_left : U.comp (fderiv ℝ P x) = ContinuousLinearMap.id ℝ X)
    (hU_right : (fderiv ℝ P x).comp U = ContinuousLinearMap.id ℝ Y) :
    (fderiv ℝ P x).inverse = U := by
  let e : X ≃L[ℝ] Y :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℝ P x) U
      (fun v ↦ DFunLike.congr_fun hU_left v)
      (fun w ↦ DFunLike.congr_fun hU_right w)
  have he : fderiv ℝ P x = (e : X →L[ℝ] Y) := rfl
  rw [he, ContinuousLinearMap.inverse_equiv]
  rfl

end Iteration

/-! ### 3. Banach Perturbation Lemma and Kantorovich Majorizing Recurrence -/

section PerturbationAndRecurrence

/-- Banach perturbation lemma: if `U₀` is the two-sided continuous linear inverse of `A₀` and
`‖U₀.comp (A₀ - A)‖ < 1` in a complete space `X`, then `A` has a two-sided continuous linear
inverse `U` with `‖U‖ ≤ ‖U₀‖ / (1 - ‖U₀.comp (A₀ - A)‖)`. -/
theorem banachPerturbation {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A₀ A : X →L[ℝ] Y} {U₀ : Y →L[ℝ] X}
    (hUA : U₀.comp A₀ = ContinuousLinearMap.id ℝ X)
    (hAU : A₀.comp U₀ = ContinuousLinearMap.id ℝ Y)
    (hlt : ‖U₀.comp (A₀ - A)‖ < 1) :
    ∃ U : Y →L[ℝ] X,
      U.comp A = ContinuousLinearMap.id ℝ X ∧
      A.comp U = ContinuousLinearMap.id ℝ Y ∧
      ‖U‖ ≤ ‖U₀‖ / (1 - ‖U₀.comp (A₀ - A)‖) := by
  let T : X →L[ℝ] X := U₀.comp (A₀ - A)
  let u : (X →L[ℝ] X)ˣ := Units.oneSub T hlt
  let v : X →L[ℝ] X := ((u⁻¹ : (X →L[ℝ] X)ˣ) : X →L[ℝ] X)
  let U : Y →L[ℝ] X := v.comp U₀
  have hu_eq : (u : X →L[ℝ] X) = U₀.comp A := by
    rw [show (u : X →L[ℝ] X) = 1 - U₀.comp (A₀ - A) from rfl,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def, hUA, sub_sub_cancel]
  have hv_left : v.comp (U₀.comp A) = ContinuousLinearMap.id ℝ X := by
    have hmul : v * (u : X →L[ℝ] X) = 1 := u.inv_mul
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def, hu_eq] at hmul
  have hu_right : (U₀.comp A).comp v = ContinuousLinearMap.id ℝ X := by
    have hmul : (u : X →L[ℝ] X) * v = 1 := u.mul_inv
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def, hu_eq] at hmul
  have hU_left : U.comp A = ContinuousLinearMap.id ℝ X := by
    rw [show U = v.comp U₀ from rfl, ContinuousLinearMap.comp_assoc]
    exact hv_left
  have hA_eq : A₀.comp (U₀.comp A) = A := by
    rw [← ContinuousLinearMap.comp_assoc, hAU, ContinuousLinearMap.id_comp]
  have hU_right : A.comp U = ContinuousLinearMap.id ℝ Y := by
    calc
      A.comp U = (A₀.comp (U₀.comp A)).comp (v.comp U₀) := by rw [hA_eq]
      _ = A₀.comp (((U₀.comp A).comp v).comp U₀) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = A₀.comp U₀ := by rw [hu_right, ContinuousLinearMap.id_comp]
      _ = ContinuousLinearMap.id ℝ Y := hAU
  have hv_eq : v = 1 + T * v := by
    have h1 : (1 - T) * v = 1 := by simp [u, v]
    rw [sub_mul, one_mul] at h1
    exact eq_add_of_sub_eq h1
  have hv_norm : ‖v‖ ≤ 1 + ‖T‖ * ‖v‖ := by
    calc
      ‖v‖ = ‖1 + T * v‖ := by rw [← hv_eq]
      _ ≤ ‖(1 : X →L[ℝ] X)‖ + ‖T * v‖ := norm_add_le _ _
      _ ≤ 1 + ‖T‖ * ‖v‖ :=
          add_le_add (ContinuousLinearMap.norm_id_le) (norm_mul_le T v)
  have h1T : 0 < 1 - ‖T‖ := sub_pos.mpr hlt
  have hv_bound : ‖v‖ ≤ 1 / (1 - ‖T‖) := by
    rw [le_div_iff₀ h1T]
    linarith
  have hU_norm : ‖U‖ ≤ ‖U₀‖ / (1 - ‖T‖) := by
    calc
      ‖U‖ = ‖v.comp U₀‖ := rfl
      _ ≤ ‖v‖ * ‖U₀‖ := ContinuousLinearMap.opNorm_comp_le v U₀
      _ ≤ (1 / (1 - ‖T‖)) * ‖U₀‖ := mul_le_mul_of_nonneg_right hv_bound (norm_nonneg U₀)
      _ = ‖U₀‖ / (1 - ‖T‖) := by ring
  exact ⟨U, hU_left, hU_right, hU_norm⟩

/-- Kantorovich scalar majorizing recurrence `(Bₖ, ηₖ, hₖ)`. -/
noncomputable def nkSeq (B₀ η₀ K : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (B₀, η₀, B₀ * η₀ * K)
  | k + 1 =>
    let (B, η, h) := nkSeq B₀ η₀ K k
    (B / (1 - h), h * η / (2 * (1 - h)), h ^ 2 / (2 * (1 - h) ^ 2))

theorem nkSeq_def (B₀ η₀ K : ℝ) (k : ℕ) :
    nkSeq B₀ η₀ K k = match k with
      | 0 => (B₀, η₀, B₀ * η₀ * K)
      | j + 1 =>
        let (B, η, h) := nkSeq B₀ η₀ K j
        (B / (1 - h), h * η / (2 * (1 - h)), h ^ 2 / (2 * (1 - h) ^ 2)) := by
  cases k <;> rfl

@[simp, grind =]
theorem nkSeq_zero (B₀ η₀ K : ℝ) :
    nkSeq B₀ η₀ K 0 = (B₀, η₀, B₀ * η₀ * K) := rfl

@[simp, grind =]
theorem nkSeq_succ (B₀ η₀ K : ℝ) (k : ℕ) :
    nkSeq B₀ η₀ K (k + 1) =
      ((nkSeq B₀ η₀ K k).1 / (1 - (nkSeq B₀ η₀ K k).2.2),
       (nkSeq B₀ η₀ K k).2.2 * (nkSeq B₀ η₀ K k).2.1 / (2 * (1 - (nkSeq B₀ η₀ K k).2.2)),
       (nkSeq B₀ η₀ K k).2.2 ^ 2 / (2 * (1 - (nkSeq B₀ η₀ K k).2.2) ^ 2)) := rfl

/-- Nonnegativity, bound `hₖ ≤ 1 / 2`, and the invariant `hₖ = Bₖ ηₖ K` along `nkSeq`. -/
theorem nkSeq_props {B₀ η₀ K : ℝ} (hB₀ : 0 ≤ B₀) (hη₀ : 0 ≤ η₀) (hK : 0 ≤ K)
    (hh₀ : B₀ * η₀ * K ≤ 1 / 2) (k : ℕ) :
    0 ≤ (nkSeq B₀ η₀ K k).1 ∧
    0 ≤ (nkSeq B₀ η₀ K k).2.1 ∧
    0 ≤ (nkSeq B₀ η₀ K k).2.2 ∧
    (nkSeq B₀ η₀ K k).2.2 ≤ 1 / 2 ∧
    (nkSeq B₀ η₀ K k).2.2 = (nkSeq B₀ η₀ K k).1 * (nkSeq B₀ η₀ K k).2.1 * K := by
  induction k with
  | zero =>
    simp only [nkSeq_zero]
    exact ⟨hB₀, hη₀, mul_nonneg (mul_nonneg hB₀ hη₀) hK, hh₀, trivial⟩
  | succ k ih =>
    rcases ih with ⟨hB, hη, hh, hle, heq⟩
    have h1h : 0 < 1 - (nkSeq B₀ η₀ K k).2.2 := by linarith
    simp only [nkSeq_succ]
    refine ⟨div_nonneg hB h1h.le, by positivity, by positivity, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    · field_simp [h1h.ne']
      rw [sq, heq]
      ring

theorem nkSeq_h_le_half {B₀ η₀ K : ℝ} (hB₀ : 0 ≤ B₀) (hη₀ : 0 ≤ η₀) (hK : 0 ≤ K)
    (hh₀ : B₀ * η₀ * K ≤ 1 / 2) (k : ℕ) :
    (nkSeq B₀ η₀ K k).2.2 ≤ 1 / 2 :=
  (nkSeq_props hB₀ hη₀ hK hh₀ k).2.2.2.1

theorem nkSeq_h_le {B₀ η₀ K : ℝ} (hB₀ : 0 ≤ B₀) (hη₀ : 0 ≤ η₀) (hK : 0 ≤ K)
    (hh₀ : B₀ * η₀ * K ≤ 1 / 2) (k : ℕ) :
    (nkSeq B₀ η₀ K k).2.2 ≤ (1 / 2) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [nkSeq_zero, pow_zero, pow_one]
    linarith
  | succ k ih =>
    have hprops := nkSeq_props hB₀ hη₀ hK hh₀ k
    have hh_nn : 0 ≤ (nkSeq B₀ η₀ K k).2.2 := hprops.2.2.1
    have hh_le : (nkSeq B₀ η₀ K k).2.2 ≤ 1 / 2 := hprops.2.2.2.1
    have hden_ge : (1 / 2 : ℝ) ≤ 2 * (1 - (nkSeq B₀ η₀ K k).2.2) ^ 2 := by nlinarith
    have hstep : (nkSeq B₀ η₀ K (k + 1)).2.2 ≤ 2 * (nkSeq B₀ η₀ K k).2.2 ^ 2 := by
      rw [nkSeq_succ]
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg (nkSeq B₀ η₀ K k).2.2)
        (by positivity : (0 : ℝ) < 1 / 2) hden_ge
      linarith
    have hsq : (nkSeq B₀ η₀ K k).2.2 ^ 2 ≤
        ((1 / 2 : ℝ) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ hh_nn ih 2
    calc
      (nkSeq B₀ η₀ K (k + 1)).2.2
          ≤ 2 * (nkSeq B₀ η₀ K k).2.2 ^ 2 := hstep
      _ ≤ 2 * ((1 / 2 : ℝ) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k)) ^ 2 := by linarith
      _ = (1 / 2) * (2 * (B₀ * η₀ * K)) ^ (2 ^ (k + 1)) := by
          rw [mul_pow, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring]
          ring

theorem nkSeq_eta_le {B₀ η₀ K : ℝ} (hB₀ : 0 ≤ B₀) (hη₀ : 0 ≤ η₀) (hK : 0 ≤ K)
    (hh₀ : B₀ * η₀ * K ≤ 1 / 2) (k : ℕ) :
    (nkSeq B₀ η₀ K k).2.1 ≤ (1 / (2 : ℝ) ^ k) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k - 1) * η₀ := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hprops := nkSeq_props hB₀ hη₀ hK hh₀ k
    have hη_nn : 0 ≤ (nkSeq B₀ η₀ K k).2.1 := hprops.2.1
    have hh_nn : 0 ≤ (nkSeq B₀ η₀ K k).2.2 := hprops.2.2.1
    have hh_le : (nkSeq B₀ η₀ K k).2.2 ≤ 1 / 2 := hprops.2.2.2.1
    have hden : 1 ≤ 2 * (1 - (nkSeq B₀ η₀ K k).2.2) := by linarith
    have hstep : (nkSeq B₀ η₀ K (k + 1)).2.1 ≤
        (nkSeq B₀ η₀ K k).2.2 * (nkSeq B₀ η₀ K k).2.1 := by
      rw [nkSeq_succ]
      exact div_le_self (mul_nonneg hh_nn hη_nn) hden
    have hh_bnd := nkSeq_h_le hB₀ hη₀ hK hh₀ k
    have hprod : (nkSeq B₀ η₀ K k).2.2 * (nkSeq B₀ η₀ K k).2.1 ≤
        ((1 / 2) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k)) *
          ((1 / (2 : ℝ) ^ k) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k - 1) * η₀) :=
      mul_le_mul hh_bnd ih hη_nn (by positivity)
    have hexp : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    calc
      (nkSeq B₀ η₀ K (k + 1)).2.1
          ≤ (nkSeq B₀ η₀ K k).2.2 * (nkSeq B₀ η₀ K k).2.1 := hstep
      _ ≤ ((1 / 2) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k)) *
            ((1 / (2 : ℝ) ^ k) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k - 1) * η₀) := hprod
      _ = ((1 / 2) * (1 / (2 : ℝ) ^ k)) *
            ((2 * (B₀ * η₀ * K)) ^ (2 ^ k) * (2 * (B₀ * η₀ * K)) ^ (2 ^ k - 1)) * η₀ := by
          ring
      _ = (1 / (2 : ℝ) ^ (k + 1)) * (2 * (B₀ * η₀ * K)) ^ (2 ^ (k + 1) - 1) * η₀ := by
          rw [← pow_add, hexp, pow_succ']
          ring

theorem nkRadius_nkSeq_eq_add_succ {B₀ η₀ K : ℝ} (hB₀ : 0 ≤ B₀) (hη₀ : 0 ≤ η₀) (hK : 0 ≤ K)
    (hh₀ : B₀ * η₀ * K ≤ 1 / 2) (k : ℕ) :
    nkRadius (nkSeq B₀ η₀ K k).2.2 (nkSeq B₀ η₀ K k).2.1 =
      (nkSeq B₀ η₀ K k).2.1 +
        nkRadius (nkSeq B₀ η₀ K (k + 1)).2.2 (nkSeq B₀ η₀ K (k + 1)).2.1 :=
  nkRadius_step (nkSeq_h_le_half hB₀ hη₀ hK hh₀ k)

end PerturbationAndRecurrence

/-! ### 4. The Newton–Kantorovich Theorem -/

section NewtonKantorovichTheorem

private lemma nk_two_mul_inv_pow_eq (n : ℕ) :
    2 * (1 / (2 : ℝ) ^ n) = 1 / (2 : ℝ) ^ ((n : ℤ) - 1) := by
  rw [zpow_sub₀ (by norm_num) (n : ℤ) 1, zpow_natCast, zpow_one]
  field_simp

private lemma nk_step_residual_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : X → Y} {x₀ : X} {R : ℝ} {K : ℝ≥0}
    (hP : ∀ x ∈ Metric.closedBall x₀ R, DifferentiableAt ℝ P x)
    (hfderiv_lip : LipschitzOnWith K (fderiv ℝ P) (Metric.closedBall x₀ R))
    {xk x₁ : X} (hxk : xk ∈ Metric.closedBall x₀ R) (hx₁ : x₁ ∈ Metric.closedBall x₀ R)
    {U : Y →L[ℝ] X} (hU_right : (fderiv ℝ P xk).comp U = ContinuousLinearMap.id ℝ Y)
    (hstep : x₁ - xk = -U (P xk)) {ηk : ℝ} (hnorm : ‖x₁ - xk‖ ≤ ηk) :
    ‖P x₁‖ ≤ ((K : ℝ) / 2) * ηk ^ 2 := by
  have hfderiv_step : fderiv ℝ P xk (x₁ - xk) = -P xk := by
    rw [hstep, map_neg]
    have happ := DFunLike.congr_fun hU_right (P xk)
    simpa [ContinuousLinearMap.comp_apply] using congrArg Neg.neg happ
  have htaylor :=
    NumericalAnalysis.NonlinearEquations.norm_sub_fderiv_le_half_mul_sq_of_lipschitzOnWith
      (convex_closedBall x₀ R) (fun z hz ↦ (hP z hz).hasFDerivAt) hfderiv_lip hxk hx₁
  have hsub : P x₁ - P xk - fderiv ℝ P xk (x₁ - xk) = P x₁ := by
    rw [hfderiv_step]
    abel
  rw [hsub] at htaylor
  have hsq : ‖x₁ - xk‖ ^ 2 ≤ ηk ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    ‖P x₁‖ ≤ ((K : ℝ) / 2) * ‖x₁ - xk‖ ^ 2 := htaylor
    _ ≤ ((K : ℝ) / 2) * ηk ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)

/-- **Newton–Kantorovich Theorem** in real Banach spaces: if `P : X → Y` is twice
Fréchet-differentiable on the closed ball `closedBall x₀ (nkRadius h₀ η₀)`, `U₀` is a two-sided
continuous linear inverse of `fderiv ℝ P x₀` with `‖U₀‖ ≤ B₀` and `‖U₀ (P x₀)‖ ≤ η₀`,
`‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K` on the ball, and `h₀ = B₀ η₀ K ≤ 1 / 2`, then `P` has a root
`xStar` in the closed ball to which `newtonKantorovichIter P x₀` converges with the quadratic error
estimates. -/
theorem newtonKantorovich {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : X → Y} {x₀ : X} {U₀ : Y →L[ℝ] X} {B₀ η₀ K h₀ : ℝ}
    (hU₀_left : U₀.comp (fderiv ℝ P x₀) = ContinuousLinearMap.id ℝ X)
    (hU₀_right : (fderiv ℝ P x₀).comp U₀ = ContinuousLinearMap.id ℝ Y)
    (hB₀ : ‖U₀‖ ≤ B₀) (hη₀ : ‖U₀ (P x₀)‖ ≤ η₀)
    (hP : ∀ x ∈ Metric.closedBall x₀ (nkRadius h₀ η₀), DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ Metric.closedBall x₀ (nkRadius h₀ η₀), DifferentiableAt ℝ (fderiv ℝ P) x)
    (hP'' : ∀ x ∈ Metric.closedBall x₀ (nkRadius h₀ η₀), ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K)
    (hh₀_def : h₀ = B₀ * η₀ * K) (hh₀_le : h₀ ≤ 1 / 2) :
    ∃ xStar ∈ Metric.closedBall x₀ (nkRadius h₀ η₀),
      P xStar = 0 ∧
      Filter.Tendsto (TauCeti.newtonIter P x₀) Filter.atTop (nhds xStar) ∧
      (∀ n : ℕ, ‖TauCeti.newtonIter P x₀ n - xStar‖ ≤
        (1 / (2 : ℝ) ^ ((n : ℤ) - 1)) * (2 * h₀) ^ (2 ^ n - 1) * η₀) ∧
      (∀ n : ℕ, 1 ≤ n → ‖TauCeti.newtonIter P x₀ n - xStar‖ ≤
        (1 / (2 : ℝ) ^ (n - 1)) * (2 * h₀) ^ (2 ^ n - 1) * η₀) := by
  let R : ℝ := nkRadius h₀ η₀
  have hB₀_nn : 0 ≤ B₀ := (norm_nonneg _).trans hB₀
  have hη₀_nn : 0 ≤ η₀ := (norm_nonneg _).trans hη₀
  have hR_nn : 0 ≤ R := nkRadius_nonneg hh₀_le hη₀_nn
  have hx₀_ball : x₀ ∈ Metric.closedBall x₀ R := Metric.mem_closedBall_self hR_nn
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hP'' x₀ hx₀_ball)
  have hh₀_prod : B₀ * η₀ * K ≤ 1 / 2 := hh₀_def ▸ hh₀_le
  let Knn : ℝ≥0 := ⟨K, hK_nn⟩
  have hfderiv_lip : LipschitzOnWith Knn (fderiv ℝ P) (Metric.closedBall x₀ R) :=
    (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le hP' fun x hx ↦ hP'' x hx
  let x : ℕ → X := TauCeti.newtonIter P x₀
  let B : ℕ → ℝ := fun k ↦ (nkSeq B₀ η₀ K k).1
  let η : ℕ → ℝ := fun k ↦ (nkSeq B₀ η₀ K k).2.1
  let h : ℕ → ℝ := fun k ↦ (nkSeq B₀ η₀ K k).2.2
  have hinv : ∀ k : ℕ,
      x k ∈ Metric.closedBall x₀ R ∧
      ‖x k - x₀‖ ≤ R - nkRadius (h k) (η k) ∧
      ∃ U : Y →L[ℝ] X,
        U.comp (fderiv ℝ P (x k)) = ContinuousLinearMap.id ℝ X ∧
        (fderiv ℝ P (x k)).comp U = ContinuousLinearMap.id ℝ Y ∧
        ‖U‖ ≤ B k ∧
        ‖U (P (x k))‖ ≤ η k := by
    intro k
    induction k with
    | zero =>
      refine ⟨hx₀_ball, ?_, U₀, hU₀_left, hU₀_right, hB₀, hη₀⟩
      simp [x, h, η, R, ← hh₀_def]
    | succ k ih =>
      rcases ih with ⟨hxk_ball, hxk_dist, U, hU_left, hU_right, hU_B, hU_eta⟩
      have hprops := nkSeq_props hB₀_nn hη₀_nn hK_nn hh₀_prod k
      have hk_B_nn : 0 ≤ B k := hprops.1
      have hk_h_le : h k ≤ 1 / 2 := hprops.2.2.2.1
      have hk_h_eq : h k = B k * η k * K := hprops.2.2.2.2
      have hprops1 := nkSeq_props hB₀_nn hη₀_nn hK_nn hh₀_prod (k + 1)
      have hclm : (fderiv ℝ P (x k)).inverse = U :=
        fderiv_inverse_eq_of_comp hU_left hU_right
      have hstep_eq : x (k + 1) - x k = -U (P (x k)) := by
        change PaperLib.Optimization.newtonIter P x₀ (k + 1) - x k = -U (P (x k))
        rw [PaperLib.Optimization.newtonIter_def, Function.iterate_succ_apply',
          ← PaperLib.Optimization.newtonIter_def, PaperLib.Optimization.newtonStep_def,
          show PaperLib.Optimization.newtonIter P x₀ k = x k from rfl, hclm]
        abel
      have hstep_norm : ‖x (k + 1) - x k‖ ≤ η k := by
        rw [hstep_eq, norm_neg]
        exact hU_eta
      have htele : nkRadius (h k) (η k) = η k + nkRadius (h (k + 1)) (η (k + 1)) :=
        nkRadius_nkSeq_eq_add_succ hB₀_nn hη₀_nn hK_nn hh₀_prod k
      have hx1_dist : ‖x (k + 1) - x₀‖ ≤ R - nkRadius (h (k + 1)) (η (k + 1)) := by
        calc
          ‖x (k + 1) - x₀‖ = ‖(x (k + 1) - x k) + (x k - x₀)‖ := by abel_nf
          _ ≤ ‖x (k + 1) - x k‖ + ‖x k - x₀‖ := norm_add_le _ _
          _ ≤ η k + (R - nkRadius (h k) (η k)) := add_le_add hstep_norm hxk_dist
          _ = R - nkRadius (h (k + 1)) (η (k + 1)) := by linarith [htele]
      have hR1_nn : 0 ≤ nkRadius (h (k + 1)) (η (k + 1)) :=
        nkRadius_nonneg hprops1.2.2.2.1 hprops1.2.1
      have hx1_ball : x (k + 1) ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        linarith
      let T : X →L[ℝ] X := U.comp (fderiv ℝ P (x k) - fderiv ℝ P (x (k + 1)))
      have hT_le : ‖T‖ ≤ h k := by
        have hlip : ‖fderiv ℝ P (x k) - fderiv ℝ P (x (k + 1))‖ ≤ K * ‖x k - x (k + 1)‖ :=
          hfderiv_lip.norm_sub_le hxk_ball hx1_ball
        calc
          ‖T‖ ≤ ‖U‖ * ‖fderiv ℝ P (x k) - fderiv ℝ P (x (k + 1))‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ B k * (K * ‖x k - x (k + 1)‖) :=
              mul_le_mul hU_B hlip (norm_nonneg _) hk_B_nn
          _ = B k * K * ‖x (k + 1) - x k‖ := by rw [norm_sub_rev]; ring
          _ ≤ B k * K * η k := mul_le_mul_of_nonneg_left hstep_norm (mul_nonneg hk_B_nn hK_nn)
          _ = h k := by rw [hk_h_eq]; ring
      have hT_lt : ‖T‖ < 1 := by linarith
      obtain ⟨U₁, hU₁_left, hU₁_right, hU₁_norm⟩ :=
        banachPerturbation hU_left hU_right hT_lt
      have hU₁_B : ‖U₁‖ ≤ B (k + 1) := by
        have hden1 : 0 < 1 - h k := by linarith
        have hden2 : 1 - h k ≤ 1 - ‖T‖ := by linarith
        calc
          ‖U₁‖ ≤ ‖U‖ / (1 - ‖T‖) := hU₁_norm
          _ ≤ B k / (1 - h k) :=
              (div_le_div_iff₀ (by linarith) hden1).mpr (mul_le_mul hU_B hden2 hden1.le hk_B_nn)
          _ = B (k + 1) := rfl
      have hP1_norm : ‖P (x (k + 1))‖ ≤ (K / 2) * (η k) ^ 2 :=
        nk_step_residual_le hP hfderiv_lip hxk_ball hx1_ball hU_right hstep_eq hstep_norm
      have hU₁_eta : ‖U₁ (P (x (k + 1)))‖ ≤ η (k + 1) := by
        have hB1_nn : 0 ≤ B (k + 1) := hprops1.1
        calc
          ‖U₁ (P (x (k + 1)))‖ ≤ ‖U₁‖ * ‖P (x (k + 1))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ B (k + 1) * ((K / 2) * (η k) ^ 2) :=
              mul_le_mul hU₁_B hP1_norm (norm_nonneg _) hB1_nn
          _ = (B k * η k * K) * η k / (2 * (1 - h k)) := by
              have h1h : 1 - (nkSeq B₀ η₀ K k).2.2 ≠ 0 := by linarith
              simp only [B, h, nkSeq_succ]
              field_simp [h1h]
          _ = η (k + 1) := by
              rw [← hk_h_eq]
              rfl
      exact ⟨hx1_ball, hx1_dist, U₁, hU₁_left, hU₁_right, hU₁_B, hU₁_eta⟩
  have hstep_data : ∀ k : ℕ, ∃ U : Y →L[ℝ] X,
      (fderiv ℝ P (x k)).comp U = ContinuousLinearMap.id ℝ Y ∧
      x (k + 1) - x k = -U (P (x k)) ∧
      ‖x (k + 1) - x k‖ ≤ η k := by
    intro k
    rcases hinv k with ⟨_, _, U, hU_left, hU_right, _, hU_eta⟩
    have hclm : (fderiv ℝ P (x k)).inverse = U :=
      fderiv_inverse_eq_of_comp hU_left hU_right
    have hstep_eq : x (k + 1) - x k = -U (P (x k)) := by
      change PaperLib.Optimization.newtonIter P x₀ (k + 1) - x k = -U (P (x k))
      rw [PaperLib.Optimization.newtonIter_def, Function.iterate_succ_apply',
        ← PaperLib.Optimization.newtonIter_def, PaperLib.Optimization.newtonStep_def,
        show PaperLib.Optimization.newtonIter P x₀ k = x k from rfl, hclm]
      abel
    refine ⟨U, hU_right, hstep_eq, ?_⟩
    rw [hstep_eq, norm_neg]
    exact hU_eta
  have hstep_le : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ η k := fun k ↦ by
    obtain ⟨_, _, _, hk⟩ := hstep_data k
    exact hk
  have hdiff_rad : ∀ n m : ℕ,
      ‖x (n + m) - x n‖ ≤ nkRadius (h n) (η n) - nkRadius (h (n + m)) (η (n + m)) := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      have htele := nkRadius_nkSeq_eq_add_succ hB₀_nn hη₀_nn hK_nn hh₀_prod (n + m)
      calc
        ‖x (n + (m + 1)) - x n‖
            = ‖(x (n + m + 1) - x (n + m)) + (x (n + m) - x n)‖ := by
              rw [add_assoc]
              abel_nf
        _ ≤ ‖x (n + m + 1) - x (n + m)‖ + ‖x (n + m) - x n‖ := norm_add_le _ _
        _ ≤ η (n + m) + (nkRadius (h n) (η n) - nkRadius (h (n + m)) (η (n + m))) :=
            add_le_add (hstep_le (n + m)) ih
        _ = nkRadius (h n) (η n) - nkRadius (h (n + (m + 1))) (η (n + (m + 1))) := by
            rw [← add_assoc]
            linarith [htele]
  have hdiff_two_eta : ∀ n m : ℕ, ‖x (n + m) - x n‖ ≤ 2 * η n := by
    intro n m
    have hprops_nm := nkSeq_props hB₀_nn hη₀_nn hK_nn hh₀_prod (n + m)
    have hprops_n := nkSeq_props hB₀_nn hη₀_nn hK_nn hh₀_prod n
    have hRnm_nn : 0 ≤ nkRadius (h (n + m)) (η (n + m)) :=
      nkRadius_nonneg hprops_nm.2.2.2.1 hprops_nm.2.1
    have hRn_le : nkRadius (h n) (η n) ≤ 2 * η n :=
      nkRadius_le_two_mul hprops_n.2.2.2.1 hprops_n.2.1
    linarith [hdiff_rad n m]
  have hη_bound : ∀ k : ℕ,
      η k ≤ (1 / (2 : ℝ) ^ k) * (2 * h₀) ^ (2 ^ k - 1) * η₀ := by
    intro k
    simpa only [η, hh₀_def] using nkSeq_eta_le hB₀_nn hη₀_nn hK_nn hh₀_prod k
  have hη_geom : ∀ k : ℕ, η k ≤ η₀ * (1 / 2 : ℝ) ^ k := by
    intro k
    have h2h0_nn : 0 ≤ 2 * h₀ := by linarith [hh₀_def, mul_nonneg (mul_nonneg hB₀_nn hη₀_nn) hK_nn]
    have hpow_le : (2 * h₀) ^ (2 ^ k - 1) ≤ 1 := pow_le_one₀ h2h0_nn (by linarith)
    calc
      η k ≤ (1 / (2 : ℝ) ^ k) * (2 * h₀) ^ (2 ^ k - 1) * η₀ := hη_bound k
      _ ≤ (1 / (2 : ℝ) ^ k) * 1 * η₀ := by
          gcongr
      _ = η₀ * (1 / 2 : ℝ) ^ k := by rw [one_div_pow]; ring
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Filter.Tendsto (fun n : ℕ ↦ 2 * η₀ * (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * η₀)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    have hbound : ∀ {a b : ℕ}, N ≤ a → a ≤ b → dist (x a) (x b) < ε := by
      intro a b ha hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hpow_mono : (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      calc
        dist (x a) (x (a + d)) = ‖x (a + d) - x a‖ := by rw [dist_comm, dist_eq_norm]
        _ ≤ 2 * η a := hdiff_two_eta a d
        _ ≤ 2 * (η₀ * (1 / 2 : ℝ) ^ a) := by linarith [hη_geom a]
        _ = 2 * η₀ * (1 / 2 : ℝ) ^ a := by ring
        _ ≤ 2 * η₀ * (1 / 2 : ℝ) ^ N := by gcongr
        _ < ε := hN
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hmn
    · exact hbound hm hmn
    · rw [dist_comm]
      exact hbound hn hmn
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htail_rad : ∀ n : ℕ, ‖x n - xStar‖ ≤ nkRadius (h n) (η n) := by
    intro n
    have hx_shift : Filter.Tendsto (fun m : ℕ ↦ x (n + m)) Filter.atTop (𝓝 xStar) := by
      simpa only [Function.comp_def, Nat.add_comm] using hx_lim.comp (tendsto_add_atTop_nat n)
    have hlim_sub : Filter.Tendsto (fun m : ℕ ↦ ‖x (n + m) - x n‖)
        Filter.atTop (𝓝 ‖xStar - x n‖) :=
      (hx_shift.sub (tendsto_const_nhds (x := x n))).norm
    have hle_m : ∀ m : ℕ, ‖x (n + m) - x n‖ ≤ nkRadius (h n) (η n) := by
      intro m
      have hprops_nm := nkSeq_props hB₀_nn hη₀_nn hK_nn hh₀_prod (n + m)
      have hRnm_nn : 0 ≤ nkRadius (h (n + m)) (η (n + m)) :=
        nkRadius_nonneg hprops_nm.2.2.2.1 hprops_nm.2.1
      linarith [hdiff_rad n m]
    rw [norm_sub_rev]
    exact le_of_tendsto hlim_sub (Filter.Eventually.of_forall hle_m)
  have hxStar_ball : xStar ∈ Metric.closedBall x₀ R := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    simpa [x, h, η, R, ← hh₀_def] using htail_rad 0
  have herr_int : ∀ n : ℕ, ‖x n - xStar‖ ≤
      (1 / (2 : ℝ) ^ ((n : ℤ) - 1)) * (2 * h₀) ^ (2 ^ n - 1) * η₀ := by
    intro n
    have hprops_n := nkSeq_props hB₀_nn hη₀_nn hK_nn hh₀_prod n
    have hRn_le : nkRadius (h n) (η n) ≤ 2 * η n :=
      nkRadius_le_two_mul hprops_n.2.2.2.1 hprops_n.2.1
    calc
      ‖x n - xStar‖ ≤ nkRadius (h n) (η n) := htail_rad n
      _ ≤ 2 * η n := hRn_le
      _ ≤ 2 * ((1 / (2 : ℝ) ^ n) * (2 * h₀) ^ (2 ^ n - 1) * η₀) := by linarith [hη_bound n]
      _ = (2 * (1 / (2 : ℝ) ^ n)) * (2 * h₀) ^ (2 ^ n - 1) * η₀ := by ring
      _ = (1 / (2 : ℝ) ^ ((n : ℤ) - 1)) * (2 * h₀) ^ (2 ^ n - 1) * η₀ := by
          rw [nk_two_mul_inv_pow_eq]
  have herr_nat : ∀ n : ℕ, 1 ≤ n → ‖x n - xStar‖ ≤
      (1 / (2 : ℝ) ^ (n - 1)) * (2 * h₀) ^ (2 ^ n - 1) * η₀ := by
    intro n hn
    have h1 := herr_int n
    have hz : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := (Int.ofNat_sub hn).symm
    rwa [hz, zpow_natCast] at h1
  have hP_res : ∀ k : ℕ, ‖P (x (k + 1))‖ ≤ (K / 2) * (η k) ^ 2 := by
    intro k
    obtain ⟨U, hU_right, hstep_eq, hstep_norm⟩ := hstep_data k
    exact nk_step_residual_le hP hfderiv_lip (hinv k).1 (hinv (k + 1)).1
      hU_right hstep_eq hstep_norm
  have hP_lim : Filter.Tendsto (fun k : ℕ ↦ ‖P (x (k + 1))‖)
      Filter.atTop (𝓝 ‖P xStar‖) :=
    ((hP xStar hxStar_ball).continuousAt.tendsto.comp
      (hx_lim.comp (tendsto_add_atTop_nat 1))).norm
  have hη_lim : Filter.Tendsto η Filter.atTop (𝓝 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ ↦ η₀ * (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul η₀
    exact squeeze_zero (fun k ↦ (nkSeq_props hB₀_nn hη₀_nn hK_nn hh₀_prod k).2.1)
      hη_geom hpow
  have hbound_lim : Filter.Tendsto (fun k : ℕ ↦ (K / 2) * (η k) ^ 2) Filter.atTop (𝓝 0) := by
    simpa using (hη_lim.pow 2).const_mul (K / 2)
  have hP_zero_lim : Filter.Tendsto (fun k : ℕ ↦ ‖P (x (k + 1))‖) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hP_res hbound_lim
  have hPxStar : P xStar = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique hP_lim hP_zero_lim)
  exact ⟨xStar, hxStar_ball, hPxStar, hx_lim, herr_int, herr_nat⟩

/-- Specialization of `newtonKantorovich` to self-maps `P : X → X` on a real Banach space. -/
theorem newtonKantorovich_self {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {P : X → X} {x₀ : X} {U₀ : X →L[ℝ] X} {B₀ η₀ K h₀ : ℝ}
    (hU₀_left : U₀.comp (fderiv ℝ P x₀) = ContinuousLinearMap.id ℝ X)
    (hU₀_right : (fderiv ℝ P x₀).comp U₀ = ContinuousLinearMap.id ℝ X)
    (hB₀ : ‖U₀‖ ≤ B₀) (hη₀ : ‖U₀ (P x₀)‖ ≤ η₀)
    (hP : ∀ x ∈ Metric.closedBall x₀ (nkRadius h₀ η₀), DifferentiableAt ℝ P x)
    (hP' : ∀ x ∈ Metric.closedBall x₀ (nkRadius h₀ η₀), DifferentiableAt ℝ (fderiv ℝ P) x)
    (hP'' : ∀ x ∈ Metric.closedBall x₀ (nkRadius h₀ η₀), ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ K)
    (hh₀_def : h₀ = B₀ * η₀ * K) (hh₀_le : h₀ ≤ 1 / 2) :
    ∃ xStar ∈ Metric.closedBall x₀ (nkRadius h₀ η₀),
      P xStar = 0 ∧
      Filter.Tendsto (TauCeti.newtonIter P x₀) Filter.atTop (nhds xStar) ∧
      (∀ n : ℕ, ‖TauCeti.newtonIter P x₀ n - xStar‖ ≤
        (1 / (2 : ℝ) ^ ((n : ℤ) - 1)) * (2 * h₀) ^ (2 ^ n - 1) * η₀) ∧
      (∀ n : ℕ, 1 ≤ n → ‖TauCeti.newtonIter P x₀ n - xStar‖ ≤
        (1 / (2 : ℝ) ^ (n - 1)) * (2 * h₀) ^ (2 ^ n - 1) * η₀) :=
  newtonKantorovich hU₀_left hU₀_right hB₀ hη₀ hP hP' hP'' hh₀_def hh₀_le

/-- Non-degenerate joint-hypothesis witness for `newtonKantorovich_self` on the nonlinear
quadratic `P(x) = x ^ 2 - 2` at `x₀ = 3 / 2` with `B₀ = 1 / 3`, `η₀ = 1 / 12`, `K = 2`, and
`h₀ = 1 / 18`. -/
theorem newtonKantorovich_witness :
    ∃ xStar ∈ Metric.closedBall (3 / 2 : ℝ) (nkRadius (1 / 18) (1 / 12)),
      xStar ^ 2 - 2 = 0 ∧
      Filter.Tendsto (TauCeti.newtonIter (fun x : ℝ ↦ x ^ 2 - 2) (3 / 2))
        Filter.atTop (nhds xStar) := by
  let P : ℝ → ℝ := fun x ↦ x ^ 2 - 2
  let U₀ : ℝ →L[ℝ] ℝ := (1 / 3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hfderiv_eq : ∀ x : ℝ, fderiv ℝ P x = (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
    intro x
    have hd : HasDerivAt P (2 * x) x := by
      convert (hasDerivAt_pow 2 x).sub_const (2 : ℝ) using 1
      ring
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp [mul_comm]
  have hfderiv_fun : fderiv ℝ P = fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ :=
    funext hfderiv_eq
  have hU₀_left : U₀.comp (fderiv ℝ P (3 / 2)) = ContinuousLinearMap.id ℝ ℝ := by
    rw [hfderiv_eq]
    ext
    simp [U₀]
    ring
  have hU₀_right : (fderiv ℝ P (3 / 2)).comp U₀ = ContinuousLinearMap.id ℝ ℝ := by
    rw [hfderiv_eq]
    ext
    simp [U₀]
    ring
  have hB₀ : ‖U₀‖ ≤ 1 / 3 := by
    calc
      ‖U₀‖ ≤ ‖(1 / 3 : ℝ)‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul_le _ _
      _ ≤ (1 / 3 : ℝ) * 1 := by
          gcongr
          · norm_num
          · exact ContinuousLinearMap.norm_id_le
      _ = 1 / 3 := by ring
  have hη₀ : ‖U₀ (P (3 / 2))‖ ≤ 1 / 12 := by
    have hval : U₀ (P (3 / 2)) = 1 / 12 := by
      simp [U₀, P]
      norm_num
    rw [hval, Real.norm_eq_abs]
    norm_num
  have hP : ∀ x ∈ Metric.closedBall (3 / 2 : ℝ) (nkRadius (1 / 18) (1 / 12)),
      DifferentiableAt ℝ P x := by
    intro x _
    have hd : HasDerivAt P (2 * x) x := by
      convert (hasDerivAt_pow 2 x).sub_const (2 : ℝ) using 1
      ring
    exact hd.differentiableAt
  have hfderiv2 : ∀ x : ℝ,
      HasFDerivAt (fderiv ℝ P)
        (ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) x := by
    intro x
    rw [hfderiv_fun]
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact (hd2.smul_const (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt
  have hP' : ∀ x ∈ Metric.closedBall (3 / 2 : ℝ) (nkRadius (1 / 18) (1 / 12)),
      DifferentiableAt ℝ (fderiv ℝ P) x :=
    fun x _ ↦ (hfderiv2 x).differentiableAt
  have hP'' : ∀ x ∈ Metric.closedBall (3 / 2 : ℝ) (nkRadius (1 / 18) (1 / 12)),
      ‖fderiv ℝ (fderiv ℝ P) x‖ ≤ 2 := by
    intro x _
    rw [(hfderiv2 x).fderiv, ContinuousLinearMap.norm_toSpanSingleton]
    calc
      ‖(2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ ‖(2 : ℝ)‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ :=
        norm_smul_le _ _
      _ ≤ 2 * 1 := by
        gcongr
        · norm_num
        · exact ContinuousLinearMap.norm_id_le
      _ = 2 := by ring
  obtain ⟨xStar, hxMem, hxZero, hxTendsto, _, _⟩ :=
    newtonKantorovich_self hU₀_left hU₀_right hB₀ hη₀ hP hP' hP''
      (by norm_num : (1 / 18 : ℝ) = (1 / 3) * (1 / 12) * 2)
      (by norm_num : (1 / 18 : ℝ) ≤ 1 / 2)
  exact ⟨xStar, hxMem, hxZero, hxTendsto⟩

end NewtonKantorovichTheorem

end Papers.arxiv_2105_05740
