module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik M. Bollt, Shane D. Ross, "Is the
   Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?", arXiv:2109.12163 (v1),
   https://arxiv.org/abs/2109.12163, DOI: https://doi.org/10.3390/math9212731. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2109_12163.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Higher-Order Planar Polynomial Family (Section 7.6)

Formalization of Section 7.6 (equations (85)--(86)) of Bollt and Ross (*Is the Finite-Time
Lyapunov Exponent Field a Koopman Eigenfunction?*, `arXiv:2109.12163v1`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:
- Shared exponential-polynomial flow infrastructure `linearExpFactor` and `planarExpPolyFlow`.
- Higher-order polynomial family `higherOrderFamilyField lam P`, explicit flow
  `higherOrderFamilyFlow`, and invariance of `{x_1 = 0}`.
- Exact `attractionRate`, linear-combination KEIG decomposition on `{P'(x_1) <= lam}`, and
  exact characterization of when `(1/2) P'(x_1)` is a single-eigenvalue `lam` KEIG (failing
  whenever `lam != 0` and `c_4 != 0`).
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2109_12163

/-! ### 0. Local Differentiation and Exponential-Polynomial Flow Infrastructure -/

section HigherOrderHelpers

private lemma hasFDerivAt_fst_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      ((1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_snd_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_add_fin_two {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy gx gy : ℝ}
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (hg : HasFDerivAt g
      (gx • EuclideanSpace.proj (𝕜 := ℝ) 0 + gy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    HasFDerivAt (fun q ↦ f q + g q)
      ((fx + gx) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (fy + gy) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine (hf.add hg).congr_fderiv ?_
  ext v; simp [add_smul]; ring

private lemma hasFDerivAt_const_mul_fin_two (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy : ℝ}
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    HasFDerivAt (fun q ↦ c * f q)
      ((c * fx) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (c * fy) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine (hf.const_mul c).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma hasFDerivAt_pow_fin_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy : ℝ}
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (n : ℕ) :
    HasFDerivAt (fun q ↦ f q ^ n)
      (((n : ℝ) * f p ^ (n - 1) * fx) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        ((n : ℝ) * f p ^ (n - 1) * fy) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine (hf.pow n).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma hasFDerivAt_congr_fin_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy : ℝ} (fx' fy' : ℝ)
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (hx : fx = fx') (hy : fy = fy') :
    HasFDerivAt f
      (fx' • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy' • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  subst hx hy; exact hf

private lemma hasDerivAt_planarVec2 {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ planarVec2 (f τ) (g τ)) (planarVec2 df dg) t := by
  have heq : (fun τ ↦ planarVec2 (f τ) (g τ)) =
      fun τ ↦ f τ • planarVec2 1 0 + g τ • planarVec2 0 1 := by
    ext τ i; fin_cases i <;> simp
  have hgoal : df • planarVec2 1 0 + dg • planarVec2 0 1 = planarVec2 df dg := by
    apply planarVec2_ext <;> simp
  rw [heq, ← hgoal]
  exact (hf.smul_const (planarVec2 1 0)).fun_add (hg.smul_const (planarVec2 0 1))

/-- Smoothly extended exponential integral factor `(e^{a t} - 1) / a` (`t` at `a = 0`). -/
noncomputable def linearExpFactor (a t : ℝ) : ℝ :=
  if a = 0 then t else (Real.exp (a * t) - 1) / a

theorem linearExpFactor_def (a t : ℝ) :
    linearExpFactor a t = if a = 0 then t else (Real.exp (a * t) - 1) / a := by rfl

@[simp]
theorem linearExpFactor_zero_time (a : ℝ) : linearExpFactor a 0 = 0 := by
  rw [linearExpFactor_def]; split_ifs <;> simp

private lemma linearExpFactor_add (a s t : ℝ) :
    linearExpFactor a (s + t) = linearExpFactor a t + Real.exp (a * t) * linearExpFactor a s := by
  rw [linearExpFactor_def, linearExpFactor_def, linearExpFactor_def]
  split_ifs with h
  · simp [h]; ring
  · field_simp [h]; rw [mul_add, Real.exp_add]; ring

private lemma continuous_linearExpFactor (a : ℝ) : Continuous (linearExpFactor a) := by
  have hfun : linearExpFactor a = fun t ↦ if a = 0 then t else (Real.exp (a * t) - 1) / a :=
    funext (linearExpFactor_def a)
  rw [hfun]
  by_cases h : a = 0
  · simp only [h, ↓reduceIte]; exact continuous_id
  · simp only [h, ↓reduceIte]
    exact (((continuous_const.mul continuous_id).rexp.sub continuous_const).div_const a)

private lemma hasDerivAt_linearExpFactor (a t : ℝ) :
    HasDerivAt (linearExpFactor a) (Real.exp (a * t)) t := by
  have hfun : linearExpFactor a = fun τ ↦ if a = 0 then τ else (Real.exp (a * τ) - 1) / a :=
    funext (linearExpFactor_def a)
  rw [hfun]
  by_cases h : a = 0
  · simp only [h, ↓reduceIte, zero_mul, Real.exp_zero]; exact hasDerivAt_id t
  · simp only [h, ↓reduceIte]
    have h1 : HasDerivAt (fun τ ↦ Real.exp (a * τ) - 1) (a * Real.exp (a * t)) t := by
      have hexp := ((hasDerivAt_id t).const_mul a).exp.sub_const 1
      refine hexp.congr_deriv ?_; simp; ring
    refine (h1.div_const a).congr_deriv ?_; field_simp [h]

private lemma continuous_range_sum {X : Type*} [TopologicalSpace X] (n : ℕ)
    (f : ℕ → X → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ Finset.range n, f k x) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    have heq : (fun x ↦ ∑ k ∈ Finset.range (n + 1), f k x) =
        (fun x ↦ ∑ k ∈ Finset.range n, f k x) + f n := by
      ext x; simp [Finset.sum_range_succ]
    rw [heq]; exact ih.add (hf n)

/-- Shared analytic flow for planar fields `x_1' = (lam / 2) x_1`,
`x_2' = -lam x_1 + (lam / 2) x_2 + P(x_1)`. -/
noncomputable def planarExpPolyFlow (lam : ℝ) (P : Polynomial ℝ) :
    Flow ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun t p := planarVec2 (p 0 * Real.exp ((lam / 2) * t))
    (Real.exp ((lam / 2) * t) * (p 1 - lam * p 0 * t +
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * p 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) t))
  cont' := by
    have ht : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.1) := continuous_fst
    have hp0 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_snd
    have hp1 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_snd
    have hexp : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.exp ((lam / 2) * q.1)) := (continuous_const.mul ht).rexp
    have h0 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        q.2 0 * Real.exp ((lam / 2) * q.1)) := hp0.mul hexp
    have hsum : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * q.2 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) q.1) :=
      continuous_range_sum (P.natDegree + 1) _ fun k ↦
        (continuous_const.mul (hp0.pow k)).mul
          ((continuous_linearExpFactor (((k : ℝ) - 1) * lam / 2)).comp ht)
    have h1 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.exp ((lam / 2) * q.1) * (q.2 1 - lam * q.2 0 * q.1 +
          ∑ k ∈ Finset.range (P.natDegree + 1),
            P.coeff k * q.2 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) q.1)) :=
      hexp.mul ((hp1.sub ((hp0.const_mul lam).mul ht)).add hsum)
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarVec2
        (q.2 0 * Real.exp ((lam / 2) * q.1))
        (Real.exp ((lam / 2) * q.1) * (q.2 1 - lam * q.2 0 * q.1 +
          ∑ k ∈ Finset.range (P.natDegree + 1),
            P.coeff k * q.2 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) q.1))) =
        fun q ↦ (q.2 0 * Real.exp ((lam / 2) * q.1)) • planarVec2 1 0 +
          (Real.exp ((lam / 2) * q.1) * (q.2 1 - lam * q.2 0 * q.1 +
            ∑ k ∈ Finset.range (P.natDegree + 1),
              P.coeff k * q.2 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) q.1)) •
            planarVec2 0 1 := by
      ext q i; fin_cases i <;> simp
    change Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarVec2 _ _)
    rw [heq]; exact (h0.smul continuous_const).add (h1.smul continuous_const)
  map_add' t₁ t₂ p := by
    refine planarVec2_ext ?_ ?_
    · simp only [planarVec2_zero, mul_add, Real.exp_add]; ring
    · simp only [planarVec2_zero, planarVec2_one]
      have hexp : Real.exp ((lam / 2) * (t₁ + t₂)) =
          Real.exp ((lam / 2) * t₁) * Real.exp ((lam / 2) * t₂) := by
        rw [mul_add, Real.exp_add]
      have hterm : ∀ k : ℕ, P.coeff k * (p 0 * Real.exp ((lam / 2) * t₂)) ^ k *
            linearExpFactor (((k : ℝ) - 1) * lam / 2) t₁ = Real.exp ((lam / 2) * t₂) *
          (P.coeff k * p 0 ^ k * (Real.exp ((((k : ℝ) - 1) * lam / 2) * t₂) *
            linearExpFactor (((k : ℝ) - 1) * lam / 2) t₁)) := fun k ↦ by
        have hpow : Real.exp ((lam / 2) * t₂) ^ k =
            Real.exp ((lam / 2) * t₂) * Real.exp ((((k : ℝ) - 1) * lam / 2) * t₂) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [mul_pow, hpow]; ring
      simp_rw [hterm, ← Finset.mul_sum, hexp]
      have hsum : ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * p 0 ^ k *
            linearExpFactor (((k : ℝ) - 1) * lam / 2) t₂ +
          ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * p 0 ^ k *
            (Real.exp ((((k : ℝ) - 1) * lam / 2) * t₂) *
              linearExpFactor (((k : ℝ) - 1) * lam / 2) t₁) =
          ∑ k ∈ Finset.range (P.natDegree + 1),
            P.coeff k * p 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) (t₁ + t₂) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [linearExpFactor_add]; ring
      rw [← hsum]; ring
  map_zero' p := by
    refine planarVec2_ext ?_ ?_ <;> simp

@[simp]
theorem planarExpPolyFlow_apply_zero (lam : ℝ) (P : Polynomial ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarExpPolyFlow lam P t p 0 = p 0 * Real.exp ((lam / 2) * t) := by
  change planarVec2 _ _ 0 = _; simp [planarVec2_zero]

theorem planarExpPolyFlow_apply_one (lam : ℝ) (P : Polynomial ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    planarExpPolyFlow lam P t p 1 = Real.exp ((lam / 2) * t) * (p 1 - lam * p 0 * t +
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * p 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) t) := by
  change planarVec2 _ _ 1 = _; simp [planarVec2_one]

private lemma hasDerivAt_planarExpPolyFlow (lam : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun τ ↦ planarExpPolyFlow lam P τ p)
      (planarVecField (fun x₁ _ ↦ (lam / 2) * x₁)
        (fun x₁ x₂ ↦ -lam * x₁ + (lam / 2) * x₂ + P.eval x₁)
        (planarExpPolyFlow lam P t p)) t := by
  have heq : (fun τ ↦ planarExpPolyFlow lam P τ p) = fun τ ↦ planarVec2
      (p 0 * Real.exp ((lam / 2) * τ))
      (Real.exp ((lam / 2) * τ) * (p 1 - lam * p 0 * τ + ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * p 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) τ)) := by
    refine funext fun τ ↦ planarVec2_ext ?_ ?_
    · rw [planarExpPolyFlow_apply_zero, planarVec2_zero]
    · rw [planarExpPolyFlow_apply_one, planarVec2_one]
  rw [heq]
  have hexp : HasDerivAt (fun τ ↦ Real.exp ((lam / 2) * τ))
      ((lam / 2) * Real.exp ((lam / 2) * t)) t := by
    have h := ((hasDerivAt_id t).const_mul (lam / 2)).exp
    refine h.congr_deriv ?_; simp; ring
  have h0 : HasDerivAt (fun τ ↦ p 0 * Real.exp ((lam / 2) * τ))
      ((lam / 2) * (planarExpPolyFlow lam P t p 0)) t := by
    refine (hexp.const_mul (p 0)).congr_deriv ?_; rw [planarExpPolyFlow_apply_zero]; ring
  have hsum_d : HasDerivAt (fun τ ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * p 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) τ)
      (∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * p 0 ^ k * Real.exp ((((k : ℝ) - 1) * lam / 2) * t)) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_linearExpFactor (((k : ℝ) - 1) * lam / 2) t).const_mul (P.coeff k * p 0 ^ k)
  have hw : HasDerivAt (fun τ ↦ p 1 - lam * p 0 * τ + ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * p 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) τ)
      (-lam * p 0 + ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * p 0 ^ k * Real.exp ((((k : ℝ) - 1) * lam / 2) * t)) t := by
    have hlin := (hasDerivAt_const t (p 1)).sub ((hasDerivAt_id t).const_mul (lam * p 0))
    exact (hlin.congr_deriv (by simp)).add hsum_d
  have h1 : HasDerivAt (fun τ ↦ Real.exp ((lam / 2) * τ) * (p 1 - lam * p 0 * τ +
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * p 0 ^ k * linearExpFactor (((k : ℝ) - 1) * lam / 2) τ))
      (-lam * (planarExpPolyFlow lam P t p 0) + (lam / 2) * (planarExpPolyFlow lam P t p 1) +
        P.eval (planarExpPolyFlow lam P t p 0)) t := by
    refine (hexp.mul hw).congr_deriv ?_
    rw [planarExpPolyFlow_apply_zero, planarExpPolyFlow_apply_one]
    have hPeval : Real.exp ((lam / 2) * t) * (∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k * p 0 ^ k * Real.exp ((((k : ℝ) - 1) * lam / 2) * t)) =
        P.eval (p 0 * Real.exp ((lam / 2) * t)) := by
      rw [Finset.mul_sum, Polynomial.eval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hpow : Real.exp ((lam / 2) * t) * Real.exp ((((k : ℝ) - 1) * lam / 2) * t) =
          Real.exp ((lam / 2) * t) ^ k := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, ← hpow]; ring
    rw [← hPeval]; ring
  simpa only [planarVecField_def] using hasDerivAt_planarVec2 h0 h1

end HigherOrderHelpers

/-! ### 1. Higher-Order Polynomial Family -/

section HigherOrderFamily

/-- Higher-order planar polynomial family `x_1' = (lam / 2) x_1`,
`x_2' = -lam x_1 + (lam / 2) x_2 + P(x_1)`. -/
noncomputable def higherOrderFamilyField (lam : ℝ) (P : Polynomial ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planarVecField (fun x₁ _ ↦ (lam / 2) * x₁) (fun x₁ x₂ ↦ -lam * x₁ + (lam / 2) * x₂ + P.eval x₁)

theorem higherOrderFamilyField_def (lam : ℝ) (P : Polynomial ℝ) :
    higherOrderFamilyField lam P =
      planarVecField
        (fun x₁ _ ↦ (lam / 2) * x₁) (fun x₁ x₂ ↦ -lam * x₁ + (lam / 2) * x₂ + P.eval x₁) := by
  rfl

@[simp]
theorem higherOrderFamilyField_apply_zero (lam : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    higherOrderFamilyField lam P p 0 = (lam / 2) * p 0 := by
  rw [higherOrderFamilyField_def, planarVecField_apply_zero]

@[simp]
theorem higherOrderFamilyField_apply_one (lam : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    higherOrderFamilyField lam P p 1 = -lam * p 0 + (lam / 2) * p 1 + P.eval (p 0) := by
  rw [higherOrderFamilyField_def, planarVecField_apply_one]

/-- Total Fréchet derivative of `higherOrderFamilyField lam P` at any point `p`. -/
theorem hasFDerivAt_higherOrderFamilyField (lam : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (higherOrderFamilyField lam P)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
        ![![lam / 2, 0], ![-lam + P.derivative.eval (p 0), lam / 2]])) p := by
  rw [higherOrderFamilyField_def]
  have hx := hasFDerivAt_fst_fin_two p
  have hy := hasFDerivAt_snd_fin_two p
  have hP0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ P.eval (q 0))
      (P.derivative.eval (p 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have hc := (P.hasDerivAt (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    refine hc.congr_fderiv ?_; ext v; simp [smul_eq_mul]
  have hU := hasFDerivAt_congr_fin_two (lam / 2) 0
    (hasFDerivAt_const_mul_fin_two (lam / 2) hx) (by ring) (by ring)
  have hV := hasFDerivAt_congr_fin_two (-lam + P.derivative.eval (p 0)) (lam / 2)
    (hasFDerivAt_add_fin_two (hasFDerivAt_add_fin_two
      (hasFDerivAt_const_mul_fin_two (-lam) hx) (hasFDerivAt_const_mul_fin_two (lam / 2) hy)) hP0)
    (by ring) (by ring)
  exact hasFDerivAt_planarVecField hU hV

/-- Exact attraction rate of `higherOrderFamilyField lam P`. -/
theorem attractionRate_higherOrderFamilyField (lam : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (higherOrderFamilyField lam P) p =
      lam / 2 - |P.derivative.eval (p 0) - lam| / 2 := by
  rw [attractionRate_fin_two_of_hasFDerivAt (hasFDerivAt_higherOrderFamilyField lam P p)]
  have hsq : (lam / 2 - lam / 2) ^ 2 + (0 + (-lam + P.derivative.eval (p 0))) ^ 2 =
      (P.derivative.eval (p 0) - lam) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]; ring

theorem attractionRate_higherOrderFamilyField_eq_min (lam : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (higherOrderFamilyField lam P) p =
      min ((1 / 2 : ℝ) * P.derivative.eval (p 0))
        (lam - (1 / 2 : ℝ) * P.derivative.eval (p 0)) := by
  rw [attractionRate_higherOrderFamilyField, min_def]; split_ifs with h
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem attractionRate_higherOrderFamilyField_eq_half_deriv_iff (lam : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (higherOrderFamilyField lam P) p = (1 / 2 : ℝ) * P.derivative.eval (p 0) ↔
      P.derivative.eval (p 0) ≤ lam := by
  rw [attractionRate_higherOrderFamilyField_eq_min, min_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- Explicit global analytic flow of `higherOrderFamilyField lam P`. -/
noncomputable def higherOrderFamilyFlow (lam : ℝ) (P : Polynomial ℝ) :
    Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  planarExpPolyFlow lam P

theorem higherOrderFamilyFlow_def (lam : ℝ) (P : Polynomial ℝ) :
    higherOrderFamilyFlow lam P = planarExpPolyFlow lam P := by rfl

@[simp]
theorem higherOrderFamilyFlow_apply_zero (lam : ℝ) (P : Polynomial ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    higherOrderFamilyFlow lam P t p 0 = p 0 * Real.exp ((lam / 2) * t) :=
  planarExpPolyFlow_apply_zero lam P t p

/-- `higherOrderFamilyFlow` differentiates to `higherOrderFamilyField` for all `t : ℝ`. -/
theorem hasDerivAt_higherOrderFamilyFlow (lam : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun τ ↦ higherOrderFamilyFlow lam P τ p)
      (higherOrderFamilyField lam P (higherOrderFamilyFlow lam P t p)) t :=
  hasDerivAt_planarExpPolyFlow lam P p t

/-- Exact invariance of `{p | p 0 = 0}` under `higherOrderFamilyFlow`. -/
theorem higherOrderFamilyFlow_xAxis_invariant (lam : ℝ) (P : Polynomial ℝ) :
    IsInvariant (higherOrderFamilyFlow lam P) {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0} := by
  rw [isInvariant_iff_image]
  rintro t _ ⟨p, hp, rfl⟩
  change p 0 = 0 at hp
  change higherOrderFamilyFlow lam P t p 0 = 0
  rw [higherOrderFamilyFlow_apply_zero, hp, zero_mul]

/-- Every monomial `x_1^n` is a Koopman eigenfunction of `higherOrderFamilyField lam P` with
eigenvalue `n * (lam / 2)`. -/
theorem isKoopmanPDE_higherOrderFamilyField_pow (lam : ℝ) (P : Polynomial ℝ) (n : ℕ) :
    IsKoopmanPDE (higherOrderFamilyField lam P) Set.univ ((n : ℝ) * (lam / 2))
      (fun p ↦ p 0 ^ n) := by
  rw [isKoopmanPDE_iff]; intro p _
  have hd := hasFDerivAt_congr_fin_two ((n : ℝ) * p 0 ^ (n - 1)) 0
    (hasFDerivAt_pow_fin_two (hasFDerivAt_fst_fin_two p) n) (by simp) (by simp)
  rw [koopmanGenOp_fin_two_of_hasFDerivAt hd, higherOrderFamilyField_apply_zero]
  cases n with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

theorem koopmanOp_higherOrderFamilyFlow_pow (lam : ℝ) (P : Polynomial ℝ) (n : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.Semigroup.koopmanOp (higherOrderFamilyFlow lam P) t (fun q ↦ q 0 ^ n) p =
      Real.exp (((n : ℝ) * (lam / 2)) * t) * p 0 ^ n := by
  simp only [Dynamics.Semigroup.koopmanOp_apply, higherOrderFamilyFlow_apply_zero, mul_pow]
  rw [← Real.exp_nat_mul]; ring_nf

/-- On `{p | P'(x_1) ≤ lam}`, `attractionRate` equals `(1/2) P'(x_1)`, a finite linear combination
of monomial Koopman eigenfunctions `x_1^k` with eigenvalues `k * (lam / 2)`. -/
theorem attractionRate_higherOrderFamilyField_eq_sum_keigs (lam : ℝ) (P : Polynomial ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : P.derivative.eval (p 0) ≤ lam) :
    attractionRate (higherOrderFamilyField lam P) p =
      ∑ k ∈ Finset.range P.natDegree,
        ((1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) * P.coeff (k + 1)) * p 0 ^ k := by
  rw [(attractionRate_higherOrderFamilyField_eq_half_deriv_iff lam P p).mpr hp]
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · have hp0 : P.derivative = 0 := Polynomial.derivative_eq_zero.mpr h0
    simp [hp0, h0]
  · rw [Polynomial.eval_eq_sum_range' (p := P.derivative) (n := P.natDegree)
      (Nat.lt_of_le_of_lt (Polynomial.natDegree_derivative_le P) (by omega)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_derivative]; push_cast; ring

theorem koopmanOp_higherOrderFamilyFlow_half_deriv (lam : ℝ) (P : Polynomial ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.Semigroup.koopmanOp (higherOrderFamilyFlow lam P) t
        (fun q ↦ (1 / 2 : ℝ) * P.derivative.eval (q 0)) p =
      ∑ k ∈ Finset.range P.natDegree,
        ((1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) * P.coeff (k + 1)) *
          Real.exp (((k : ℝ) * (lam / 2)) * t) * p 0 ^ k := by
  rw [Dynamics.Semigroup.koopmanOp_apply]
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · have hp0 : P.derivative = 0 := Polynomial.derivative_eq_zero.mpr h0
    simp [hp0, h0]
  · rw [Polynomial.eval_eq_sum_range' (p := P.derivative) (n := P.natDegree)
      (Nat.lt_of_le_of_lt (Polynomial.natDegree_derivative_le P) (by omega)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_derivative]
    have hk := koopmanOp_higherOrderFamilyFlow_pow lam P k t p
    simp only [Dynamics.Semigroup.koopmanOp_apply] at hk
    rw [hk]; push_cast; ring

/-- Action of the Koopman generator of `higherOrderFamilyField lam P` on `c0 * P'(x_1)`. -/
theorem koopmanGenOp_higherOrderFamilyField_mul_deriv (lam c0 : ℝ) (P : Polynomial ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    koopmanGenOp (higherOrderFamilyField lam P) (fun q ↦ c0 * P.derivative.eval (q 0)) p =
      c0 * (lam / 2) * p 0 * P.derivative.derivative.eval (p 0) := by
  have h1 := ((P.derivative.hasDerivAt (p 0)).comp_hasFDerivAt p
    (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).const_mul c0
  have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ c0 * P.derivative.eval (q 0))
      ((c0 * P.derivative.derivative.eval (p 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    refine h1.congr_fderiv ?_; ext v; simp [smul_eq_mul]; ring
  rw [koopmanGenOp_fin_two_of_hasFDerivAt hd, higherOrderFamilyField_apply_zero]; ring

/-- `c0 * P'(x_1)` (`c0 ≠ 0`) is a single-eigenvalue `lam` Koopman eigenfunction on a nonempty
open set `U` iff `lam = 0` or `P'` is a scalar multiple of `X^2`. -/
theorem isKoopmanPDE_higherOrderFamilyField_mul_deriv_iff (lam : ℝ) {c0 : ℝ} (hc0 : c0 ≠ 0)
    (P : Polynomial ℝ) {U : Set (EuclideanSpace ℝ (Fin 2))} (hUo : IsOpen U) (hUne : U.Nonempty) :
    IsKoopmanPDE (higherOrderFamilyField lam P) U lam (fun q ↦ c0 * P.derivative.eval (q 0)) ↔
      lam = 0 ∨ ∃ c : ℝ, P.derivative = Polynomial.C c * Polynomial.X ^ 2 := by
  rw [isKoopmanPDE_iff]; simp_rw [koopmanGenOp_higherOrderFamilyField_mul_deriv]
  constructor
  · intro h
    by_cases hlam : lam = 0
    · exact Or.inl hlam
    · right
      obtain ⟨p₀, hp₀⟩ := hUne
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo p₀ hp₀
      let R : Polynomial ℝ := Polynomial.X * P.derivative.derivative - 2 * P.derivative
      have hR_zero : ∀ x ∈ Set.Ioo (p₀ 0 - r) (p₀ 0 + r), Polynomial.IsRoot R x := by
        intro x hx
        have hmem : planarVec2 x (p₀ 1) ∈ U := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : planarVec2 x (p₀ 1) - p₀ =
              (x - p₀ 0) • EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ) := by
            ext i; fin_cases i <;> simp [EuclideanSpace.single]
          rw [hdiff, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
          exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hx_eq := h (planarVec2 x (p₀ 1)) hmem
        simp only [planarVec2_zero] at hx_eq
        have hfac : (c0 * lam / 2) * (x * P.derivative.derivative.eval x -
            2 * P.derivative.eval x) = 0 := by linarith
        have hroot := (mul_eq_zero.mp hfac).resolve_left
          (div_ne_zero (mul_ne_zero hc0 hlam) two_ne_zero)
        change R.eval x = 0
        simpa only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_ofNat] using hroot
      have hR : R = 0 := Polynomial.eq_zero_of_infinite_isRoot R
        ((Set.Ioo_infinite (by linarith)).mono hR_zero)
      refine ⟨P.derivative.coeff 2, ?_⟩
      ext k
      have hk := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff k) hR
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_zero, Polynomial.coeff_ofNat_mul,
        sub_eq_zero] at hk
      rcases k with _ | k
      · simp only [Polynomial.coeff_X_mul_zero] at hk
        have hzero : (Polynomial.C (P.derivative.coeff 2) * Polynomial.X ^ 2).coeff 0 = 0 := by
          simp
        rw [hzero]
        linarith
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hk
        simp only [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h2
        · have hk1 : k = 1 := by omega
          subst hk1; rfl
        · have hne : ((k : ℝ) + 1 - 2) ≠ 0 := by
            intro heq; apply h2
            have hnat : k + 1 = 2 := by exact_mod_cast (show (k : ℝ) + 1 = 2 by linarith)
            omega
          have hmul : ((k : ℝ) + 1 - 2) * P.derivative.coeff (k + 1) = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_left hne
  · rintro (rfl | ⟨c, hc⟩) p _
    · ring
    · rw [hc]
      simp only [Polynomial.derivative_C_mul_X_sq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring

/-- Counterexample with `c4 ≠ 0` and `lam ≠ 0`: for `P = X^3 + X^4` and `lam = 1`, neither the
signed `-(1/2) P'` nor the true `attractionRate` on `{P' < 1}` is a Koopman eigenfunction. -/
theorem higherOrderFamilyField_c4_not_isKoopmanPDE_signed_half_deriv :
    ¬ IsKoopmanPDE (higherOrderFamilyField 1 (Polynomial.X ^ 3 + Polynomial.X ^ 4)) Set.univ 1
      (fun q ↦ -(1 / 2 : ℝ) * (Polynomial.X ^ 3 + Polynomial.X ^ 4).derivative.eval (q 0)) := by
  rw [isKoopmanPDE_higherOrderFamilyField_mul_deriv_iff 1 (by norm_num) _ isOpen_univ
    ⟨0, Set.mem_univ _⟩]
  rintro (h | ⟨c, hc⟩)
  · norm_num at h
  · have h3 := congrArg (fun Q : Polynomial ℝ ↦ Q.eval 1 - Q.eval (-1)) hc
    simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] at h3
    norm_num at h3

theorem higherOrderFamilyField_c4_attractionRate_not_isKoopmanPDE (μ : ℝ) :
    ¬ IsKoopmanPDE (higherOrderFamilyField 1 (Polynomial.X ^ 3 + Polynomial.X ^ 4))
      {p : EuclideanSpace ℝ (Fin 2) |
        (Polynomial.X ^ 3 + Polynomial.X ^ 4).derivative.eval (p 0) < 1} μ
      (attractionRate (higherOrderFamilyField 1 (Polynomial.X ^ 3 + Polynomial.X ^ 4))) := by
  rw [isKoopmanPDE_iff]; intro h
  let P : Polynomial ℝ := Polynomial.X ^ 3 + Polynomial.X ^ 4
  have hP'_eval (x : ℝ) : P.derivative.eval x = 3 * x ^ 2 + 4 * x ^ 3 := by
    simp only [P, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    norm_num
  have hP''_eval (x : ℝ) : P.derivative.derivative.eval x = 6 * x + 12 * x ^ 2 := by
    have hP' :
        P.derivative = Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X ^ 3 := by
      apply Polynomial.funext; intro t; rw [Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_X, hP'_eval]
    rw [hP']
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    norm_num
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {q | P.derivative.eval (q 0) < 1}
  have hU_open : IsOpen U := isOpen_lt
    (P.derivative.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous) continuous_const
  have eval_at (x : ℝ) (hx : P.derivative.eval x < 1) :
      (3 / 2 : ℝ) * x ^ 2 + 3 * x ^ 3 = μ * ((3 / 2) * x ^ 2 + 2 * x ^ 3) := by
    let p0 := planarVec2 x 0
    have hp0 : p0 ∈ U := by simpa [U, p0] using hx
    have heq : attractionRate (higherOrderFamilyField 1 P) =ᶠ[𝓝 p0]
        fun q ↦ (1 / 2 : ℝ) * P.derivative.eval (q 0) :=
      Filter.Eventually.mono (hU_open.mem_nhds hp0) fun q hq ↦
        (attractionRate_higherOrderFamilyField_eq_half_deriv_iff 1 P q).mpr hq.le
    have hval := h p0 hp0
    rw [koopmanGenOp_def, heq.fderiv_eq, ← koopmanGenOp_def, heq.eq_of_nhds,
      koopmanGenOp_higherOrderFamilyField_mul_deriv] at hval
    simp only [p0, planarVec2_zero] at hval
    rw [hP'_eval, hP''_eval] at hval; linarith
  have hx1 : P.derivative.eval (-1) < 1 := by rw [hP'_eval]; norm_num
  have hx2 : P.derivative.eval (-1 / 2) < 1 := by rw [hP'_eval]; norm_num
  have h1 := eval_at (-1) hx1; have h2 := eval_at (-1 / 2) hx2; linarith

end HigherOrderFamily

end Papers.arxiv_2109_12163
