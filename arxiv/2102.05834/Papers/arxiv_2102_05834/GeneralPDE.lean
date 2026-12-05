module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Ashok Kumar,
   Bankteshwar Tiwari, "On minimal surfaces immersed in three dimensional Kropina Minkowski
   space", arXiv:2102.05834, https://arxiv.org/abs/2102.05834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05834.KropinaMetric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General Minimal Surface PDE in Three-Dimensional Kropina Minkowski Space

Formalizes the first and second 1-jet partial derivatives of the surface area squared `C²`, the
area element `C`, the Matsumoto/Kropina jet invariant `E`, and the induced Busemann--Hausdorff
density `ℱ = 4 C³ / E`, together with the normal-orthogonality identities, the repaired general
minimal-surface PDE characterization (Theorem 2.1), its agreement with the paper's literal equation
along normal variations, and an explicit smooth minimal-cone counterexample showing that the
literal equation fails along tangential variations.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Matrix FinslerGeometry
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2102_05834

attribute [local instance] elementwiseTopologicalSpace

/-! ### 1. Private Jet-Calculus and Coordinate-Derivative Helpers -/

section Helpers

private def jetEntryCLM {m n : ℕ} (r : Fin m) (c : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ where
  toFun w := w r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply c).comp (continuous_apply r)

private lemma contDiff_jetEntry {m n : ℕ} (r : Fin m) (c : Fin n) :
    ContDiff ℝ ∞ (fun w : Matrix (Fin m) (Fin n) ℝ ↦ w r c) :=
  (jetEntryCLM r c).contDiff

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hg0 : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hg0)

private lemma euclideanSpace_single_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin n)) j = if j = i then a else 0 := by
  simp [EuclideanSpace.single]

private lemma sum_contraction_factor
    (A B : Fin 3 → Fin 2 → ℝ) (D : Fin 3 → Fin 2 → Fin 2 → ℝ) (v : Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      D j ε η * v i * (A i ε * B j η) =
    ∑ ε : Fin 2, (∑ i : Fin 3, A i ε * v i) *
      (∑ j : Fin 3, ∑ η : Fin 2, B j η * D j ε η) := by
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
          D j ε η * v i * (A i ε * B j η)
      = ∑ i : Fin 3, ∑ ε : Fin 2, ∑ j : Fin 3, ∑ η : Fin 2,
          D j ε η * v i * (A i ε * B j η) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ ε : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3, ∑ η : Fin 2,
          D j ε η * v i * (A i ε * B j η) := Finset.sum_comm
    _ = ∑ ε : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3, ∑ η : Fin 2,
          A i ε * v i * (B j η * D j ε η) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma contDiffAt_eventually_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  obtain ⟨s, hs, hcs⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  exact (hcs.differentiableOn two_ne_zero).eventually_differentiableAt hs

private lemma jetPartialDeriv2_eq_jetPartialDeriv {m n : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → ℝ) (z : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin m) (ε η : Fin n) :
    jetPartialDeriv2 g z i ε j η =
      jetPartialDeriv (fun w ↦ jetPartialDeriv g w i ε) z j η := rfl

private lemma jetPartialDeriv_sq {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {z : Matrix (Fin m) (Fin n) ℝ} (hg : DifferentiableAt ℝ g z) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ g w ^ 2) z i ε = 2 * g z * jetPartialDeriv g z i ε := by
  have hfun : (fun w ↦ g w ^ 2) = fun w ↦ g w * g w := funext fun w ↦ sq (g w)
  rw [hfun, jetPartialDeriv_mul hg hg]
  ring

private lemma jetPartialDeriv_pow_three {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {z : Matrix (Fin m) (Fin n) ℝ} (hg : DifferentiableAt ℝ g z) (i : Fin m) (ε : Fin n) :
    jetPartialDeriv (fun w ↦ g w ^ 3) z i ε = 3 * g z ^ 2 * jetPartialDeriv g z i ε := by
  have hfun : (fun w ↦ g w ^ 3) = fun w ↦ g w * (g w * g w) :=
    funext fun w ↦ by ring
  rw [hfun, jetPartialDeriv_mul hg (hg.fun_mul hg), jetPartialDeriv_mul hg hg]
  ring

private lemma jetPartialDeriv2_sq {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {z : Matrix (Fin m) (Fin n) ℝ} (hg : ContDiffAt ℝ 2 g z)
    (i j : Fin m) (ε η : Fin n) :
    jetPartialDeriv2 (fun w ↦ g w ^ 2) z i ε j η =
      2 * jetPartialDeriv g z i ε * jetPartialDeriv g z j η +
        2 * g z * jetPartialDeriv2 g z i ε j η := by
  have hev : (fun w ↦ jetPartialDeriv (fun u ↦ g u ^ 2) w i ε) =ᶠ[𝓝 z]
      fun w ↦ 2 * (g w * jetPartialDeriv g w i ε) := by
    filter_upwards [contDiffAt_eventually_differentiableAt hg] with w hw
    rw [jetPartialDeriv_sq hw, mul_assoc]
  rw [jetPartialDeriv2_eq_jetPartialDeriv, jetPartialDeriv_congr_of_eventuallyEq hev,
    jetPartialDeriv_const_mul,
    jetPartialDeriv_mul (hg.differentiableAt two_ne_zero)
      (differentiableAt_jetPartialDeriv_of_contDiffAt hg i ε)]
  rw [← jetPartialDeriv2_eq_jetPartialDeriv]
  ring

private lemma jetPartialDeriv2_add {m n : ℕ} {g₁ g₂ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {z : Matrix (Fin m) (Fin n) ℝ} (hg₁ : ContDiffAt ℝ 2 g₁ z) (hg₂ : ContDiffAt ℝ 2 g₂ z)
    (i j : Fin m) (ε η : Fin n) :
    jetPartialDeriv2 (fun w ↦ g₁ w + g₂ w) z i ε j η =
      jetPartialDeriv2 g₁ z i ε j η + jetPartialDeriv2 g₂ z i ε j η := by
  have hev : (fun w ↦ jetPartialDeriv (fun u ↦ g₁ u + g₂ u) w i ε) =ᶠ[𝓝 z]
      fun w ↦ jetPartialDeriv g₁ w i ε + jetPartialDeriv g₂ w i ε := by
    filter_upwards [contDiffAt_eventually_differentiableAt hg₁,
      contDiffAt_eventually_differentiableAt hg₂] with w hw₁ hw₂
    exact jetPartialDeriv_add hw₁ hw₂ i ε
  rw [jetPartialDeriv2_eq_jetPartialDeriv, jetPartialDeriv_congr_of_eventuallyEq hev,
    jetPartialDeriv_add (differentiableAt_jetPartialDeriv_of_contDiffAt hg₁ i ε)
      (differentiableAt_jetPartialDeriv_of_contDiffAt hg₂ i ε)]
  rfl

private lemma jetPartialDeriv2_const_mul {m n : ℕ} (c : ℝ) {g : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {z : Matrix (Fin m) (Fin n) ℝ} (i j : Fin m) (ε η : Fin n) :
    jetPartialDeriv2 (fun w ↦ c * g w) z i ε j η = c * jetPartialDeriv2 g z i ε j η := by
  have hfun : (fun w ↦ jetPartialDeriv (fun u ↦ c * g u) w i ε) =
      fun w ↦ c * jetPartialDeriv g w i ε :=
    funext fun w ↦ jetPartialDeriv_const_mul c g w i ε
  rw [jetPartialDeriv2_eq_jetPartialDeriv, hfun, jetPartialDeriv_const_mul]
  rfl

private def jetMinor2 (a b : Fin 3) (z : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  z a 0 * z b 1 - z b 0 * z a 1

private lemma contDiff_jetMinor2 (a b : Fin 3) : ContDiff ℝ ∞ (jetMinor2 a b) :=
  ((contDiff_jetEntry a 0).mul (contDiff_jetEntry b 1)).sub
    ((contDiff_jetEntry b 0).mul (contDiff_jetEntry a 1))

private lemma jetPartialDeriv_jetMinor2 (a b : Fin 3) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv (jetMinor2 a b) z i ε =
      (-1 : ℝ) ^ (ε : ℕ) *
        ((if i = a then z b (1 - ε) else 0) - (if i = b then z a (1 - ε) else 0)) := by
  have hfun : jetMinor2 a b = fun w : Matrix (Fin 3) (Fin 2) ℝ ↦
      w a 0 * w b 1 - w b 0 * w a 1 := rfl
  have h1 : DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ w a 0) z :=
    (contDiff_jetEntry a 0).differentiable (by simp) z
  have h2 : DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ w b 1) z :=
    (contDiff_jetEntry b 1).differentiable (by simp) z
  have h3 : DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ w b 0) z :=
    (contDiff_jetEntry b 0).differentiable (by simp) z
  have h4 : DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ w a 1) z :=
    (contDiff_jetEntry a 1).differentiable (by simp) z
  rw [hfun, jetPartialDeriv_sub (h1.fun_mul h2) (h3.fun_mul h4), jetPartialDeriv_mul h1 h2,
    jetPartialDeriv_mul h3 h4, jetPartialDeriv_entry, jetPartialDeriv_entry,
    jetPartialDeriv_entry, jetPartialDeriv_entry]
  fin_cases ε <;> simp

private lemma jetPartialDeriv2_jetMinor2 (a b : Fin 3) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) :
    jetPartialDeriv2 (jetMinor2 a b) z i ε j η =
      if η = 1 - ε then
        (-1 : ℝ) ^ (ε : ℕ) *
          ((if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0))
      else 0 := by
  have hfun : (fun w ↦ jetPartialDeriv (jetMinor2 a b) w i ε) =
      fun w ↦ (-1 : ℝ) ^ (ε : ℕ) *
        ((if i = a then w b (1 - ε) else 0) - (if i = b then w a (1 - ε) else 0)) :=
    funext fun w ↦ jetPartialDeriv_jetMinor2 a b w i ε
  have hdiff : ∀ c d : Fin 3, DifferentiableAt ℝ
      (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ if i = c then w d (1 - ε) else 0) z := by
    intro c d
    by_cases h : i = c
    · simp only [h, ↓reduceIte]; exact (contDiff_jetEntry d (1 - ε)).differentiable (by simp) z
    · simp only [h, ↓reduceIte]; exact differentiableAt_const 0
  have hterm : ∀ c d : Fin 3,
      jetPartialDeriv (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦
        if i = c then w d (1 - ε) else 0) z j η =
        if i = c ∧ j = d ∧ η = 1 - ε then 1 else 0 := by
    intro c d
    by_cases hc : i = c
    · simp only [hc, ↓reduceIte, jetPartialDeriv_entry, true_and]
    · simp only [hc, ↓reduceIte, jetPartialDeriv_const, false_and]
  rw [jetPartialDeriv2_eq_jetPartialDeriv, hfun, jetPartialDeriv_const_mul,
    jetPartialDeriv_sub (hdiff a b) (hdiff b a), hterm a b, hterm b a]
  by_cases hη : η = 1 - ε
  · simp only [hη, ↓reduceIte, and_true]
  · simp only [hη, ↓reduceIte, and_false, sub_self, mul_zero]

private lemma jetPartialDeriv_jetGramMatrix (z : Matrix (Fin 3) (Fin 2) ℝ)
    (a b : Fin 2) (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ jetGramMatrix w a b) z i ε =
      (if ε = a then z i b else 0) + (if ε = b then z i a else 0) := by
  have hfun : (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ jetGramMatrix w a b) =
      fun w ↦ ∑ k : Fin 3, w k a * w k b :=
    funext fun w ↦ jetGramMatrix_apply w a b
  rw [hfun, jetPartialDeriv_sum]
  · simp_rw [show ∀ k : Fin 3,
      jetPartialDeriv (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ w k a * w k b) z i ε =
        (if i = k ∧ ε = a then 1 else 0) * z k b + z k a * (if i = k ∧ ε = b then 1 else 0) by
      intro k
      rw [jetPartialDeriv_mul ((contDiff_jetEntry k a).differentiable (by simp) z)
          ((contDiff_jetEntry k b).differentiable (by simp) z),
        jetPartialDeriv_entry, jetPartialDeriv_entry]]
    fin_cases i <;> simp [Fin.sum_univ_three]
  · intro k _
    exact ((contDiff_jetEntry k a).differentiable (by simp) z).fun_mul
      ((contDiff_jetEntry k b).differentiable (by simp) z)

private lemma contDiff_jetGramMatrix_entry (a b : Fin 2) :
    ContDiff ℝ ∞ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ jetGramMatrix w a b) := by
  have hfun : (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ jetGramMatrix w a b) =
      fun w ↦ ∑ k : Fin 3, w k a * w k b :=
    funext fun w ↦ jetGramMatrix_apply w a b
  rw [hfun]
  exact ContDiff.sum fun k _ ↦ (contDiff_jetEntry k a).mul (contDiff_jetEntry k b)

private lemma partialDeriv_eq_deriv_line {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (ε : Fin n) :
    partialDeriv f x ε =
      deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single ε (1 : ℝ))) 0 := by
  rw [partialDeriv_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single ε (1 : ℝ))
      (EuclideanSpace.single ε (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single ε (1 : ℝ))).const_add x
  have h0 : x + (0 : ℝ) • EuclideanSpace.single ε (1 : ℝ) = x := by simp
  have hhf : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single ε (1 : ℝ)) := by
    simpa [h0] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single ε (1 : ℝ)))
      (fderiv ℝ f x (EuclideanSpace.single ε (1 : ℝ))) 0 :=
    hhf.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

end Helpers

/-! ### 2. Jet Area Squared and Explicit First/Second Jet Partial Derivatives -/

section JetDerivatives

/-- The squared surface area element `C² = det(zᵀ z)` on 1-jets `z : Matrix (Fin 3) (Fin 2) ℝ`. -/
noncomputable def jetAreaSq (z : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  (jetGramMatrix z).det

/-- Definitional formula for `jetAreaSq`. -/
theorem jetAreaSq_def : jetAreaSq = fun z ↦ (jetGramMatrix z).det := by rfl

/-- Pointwise evaluation of `jetAreaSq`. -/
@[simp, grind =]
theorem jetAreaSq_apply (z : Matrix (Fin 3) (Fin 2) ℝ) :
    jetAreaSq z = (jetGramMatrix z).det := by rfl

/-- `jetAreaSq z` equals the square of `jetAreaElement z`. -/
theorem jetAreaSq_eq_sq_jetAreaElement (z : Matrix (Fin 3) (Fin 2) ℝ) :
    jetAreaSq z = jetAreaElement z ^ 2 := by
  rw [jetAreaSq_apply, sq_jetAreaElement]

/-- `jetAreaSq z` equals the squared Euclidean norm of `surfaceNormalCross z`. -/
theorem jetAreaSq_eq_norm_sq_surfaceNormalCross (z : Matrix (Fin 3) (Fin 2) ℝ) :
    jetAreaSq z = ‖surfaceNormalCross z‖ ^ 2 := by
  rw [jetAreaSq_apply, norm_sq_surfaceNormalCross_eq_det_jetGramMatrix]

/-- Each coordinate of `surfaceNormalCross` is `C^∞` on the 1-jet space. -/
theorem contDiff_surfaceNormalCross_coord (k : Fin 3) :
    ContDiff ℝ ∞ (fun z : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross z k) := by
  fin_cases k
  · have h : (fun z : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross z 0) = jetMinor2 1 2 :=
      funext surfaceNormalCross_zero
    exact h ▸ contDiff_jetMinor2 1 2
  · have h : (fun z : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross z 1) = jetMinor2 2 0 :=
      funext surfaceNormalCross_one
    exact h ▸ contDiff_jetMinor2 2 0
  · have h : (fun z : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross z 2) = jetMinor2 0 1 :=
      funext surfaceNormalCross_two
    exact h ▸ contDiff_jetMinor2 0 1

/-- `jetAreaSq` is `C^∞` on the 1-jet space. -/
theorem contDiff_jetAreaSq : ContDiff ℝ ∞ jetAreaSq := by
  have hfun : jetAreaSq = fun w : Matrix (Fin 3) (Fin 2) ℝ ↦
      jetGramMatrix w 0 0 * jetGramMatrix w 1 1 -
        jetGramMatrix w 0 1 * jetGramMatrix w 1 0 :=
    funext fun w ↦ by rw [jetAreaSq_apply, Matrix.det_fin_two]
  rw [hfun]
  exact ((contDiff_jetGramMatrix_entry 0 0).mul (contDiff_jetGramMatrix_entry 1 1)).sub
    ((contDiff_jetGramMatrix_entry 0 1).mul (contDiff_jetGramMatrix_entry 1 0))

/-- First jet partial derivative of the 0th coordinate of `surfaceNormalCross`. -/
theorem jetPartialDeriv_surfaceNormalCross_zero (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv (fun w ↦ surfaceNormalCross w 0) z i ε =
      (-1 : ℝ) ^ (ε : ℕ) *
        ((if i = 1 then z 2 (1 - ε) else 0) - (if i = 2 then z 1 (1 - ε) else 0)) := by
  have h : (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 0) = jetMinor2 1 2 :=
    funext surfaceNormalCross_zero
  rw [h]; exact jetPartialDeriv_jetMinor2 1 2 z i ε

/-- First jet partial derivative of the 1st coordinate of `surfaceNormalCross`. -/
theorem jetPartialDeriv_surfaceNormalCross_one (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv (fun w ↦ surfaceNormalCross w 1) z i ε =
      (-1 : ℝ) ^ (ε : ℕ) *
        ((if i = 2 then z 0 (1 - ε) else 0) - (if i = 0 then z 2 (1 - ε) else 0)) := by
  have h : (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 1) = jetMinor2 2 0 :=
    funext surfaceNormalCross_one
  rw [h]; exact jetPartialDeriv_jetMinor2 2 0 z i ε

/-- First jet partial derivative of the 2nd coordinate of `surfaceNormalCross`. -/
theorem jetPartialDeriv_surfaceNormalCross_two (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv (fun w ↦ surfaceNormalCross w 2) z i ε =
      (-1 : ℝ) ^ (ε : ℕ) *
        ((if i = 0 then z 1 (1 - ε) else 0) - (if i = 1 then z 0 (1 - ε) else 0)) := by
  have h : (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 2) = jetMinor2 0 1 :=
    funext surfaceNormalCross_two
  rw [h]; exact jetPartialDeriv_jetMinor2 0 1 z i ε

/-- Second jet partial derivative of the 0th coordinate of `surfaceNormalCross`. -/
theorem jetPartialDeriv2_surfaceNormalCross_zero (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) :
    jetPartialDeriv2 (fun w ↦ surfaceNormalCross w 0) z i ε j η =
      if η = 1 - ε then
        (-1 : ℝ) ^ (ε : ℕ) *
          ((if i = 1 ∧ j = 2 then 1 else 0) - (if i = 2 ∧ j = 1 then 1 else 0))
      else 0 := by
  have h : (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 0) = jetMinor2 1 2 :=
    funext surfaceNormalCross_zero
  rw [h]; exact jetPartialDeriv2_jetMinor2 1 2 z i j ε η

/-- Second jet partial derivative of the 1st coordinate of `surfaceNormalCross`. -/
theorem jetPartialDeriv2_surfaceNormalCross_one (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) :
    jetPartialDeriv2 (fun w ↦ surfaceNormalCross w 1) z i ε j η =
      if η = 1 - ε then
        (-1 : ℝ) ^ (ε : ℕ) *
          ((if i = 2 ∧ j = 0 then 1 else 0) - (if i = 0 ∧ j = 2 then 1 else 0))
      else 0 := by
  have h : (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 1) = jetMinor2 2 0 :=
    funext surfaceNormalCross_one
  rw [h]; exact jetPartialDeriv2_jetMinor2 2 0 z i j ε η

/-- Second jet partial derivative of the 2nd coordinate of `surfaceNormalCross`. -/
theorem jetPartialDeriv2_surfaceNormalCross_two (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) :
    jetPartialDeriv2 (fun w ↦ surfaceNormalCross w 2) z i ε j η =
      if η = 1 - ε then
        (-1 : ℝ) ^ (ε : ℕ) *
          ((if i = 0 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 0 then 1 else 0))
      else 0 := by
  have h : (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 2) = jetMinor2 0 1 :=
    funext surfaceNormalCross_two
  rw [h]; exact jetPartialDeriv2_jetMinor2 0 1 z i j ε η

/-- Explicit first jet partial derivative of `jetAreaSq` in terms of `z` and `jetGramMatrix z`. -/
theorem jetPartialDeriv_jetAreaSq (z : Matrix (Fin 3) (Fin 2) ℝ) (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv jetAreaSq z i ε =
      2 * (z i ε * jetGramMatrix z (1 - ε) (1 - ε) -
        z i (1 - ε) * jetGramMatrix z ε (1 - ε)) := by
  have hfun : jetAreaSq = fun w : Matrix (Fin 3) (Fin 2) ℝ ↦
      jetGramMatrix w 0 0 * jetGramMatrix w 1 1 -
        jetGramMatrix w 0 1 * jetGramMatrix w 1 0 :=
    funext fun w ↦ by rw [jetAreaSq_apply, Matrix.det_fin_two]
  have hd : ∀ a b : Fin 2,
      DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ jetGramMatrix w a b) z :=
    fun a b ↦ (contDiff_jetGramMatrix_entry a b).differentiable (by simp) z
  rw [hfun, jetPartialDeriv_sub ((hd 0 0).fun_mul (hd 1 1)) ((hd 0 1).fun_mul (hd 1 0)),
    jetPartialDeriv_mul (hd 0 0) (hd 1 1), jetPartialDeriv_mul (hd 0 1) (hd 1 0),
    jetPartialDeriv_jetGramMatrix, jetPartialDeriv_jetGramMatrix,
    jetPartialDeriv_jetGramMatrix, jetPartialDeriv_jetGramMatrix]
  have hsym : jetGramMatrix z 1 0 = jetGramMatrix z 0 1 := by
    simp only [jetGramMatrix_apply, mul_comm]
  fin_cases ε <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, sub_zero, sub_self, ↓reduceIte,
      zero_ne_one, one_ne_zero, zero_add, add_zero, hsym] <;> ring

/-- Explicit second jet partial derivative of `jetAreaSq` in terms of `z` and `jetGramMatrix z`. -/
theorem jetPartialDeriv2_jetAreaSq (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) :
    jetPartialDeriv2 jetAreaSq z i ε j η =
      if ε = η then
        2 * ((if i = j then jetGramMatrix z (1 - ε) (1 - ε) else 0) -
          z i (1 - ε) * z j (1 - ε))
      else
        2 * (2 * z i ε * z j (1 - ε) - z i (1 - ε) * z j ε -
          if i = j then jetGramMatrix z ε (1 - ε) else 0) := by
  have hfun : (fun w ↦ jetPartialDeriv jetAreaSq w i ε) =
      fun w ↦ 2 * (w i ε * jetGramMatrix w (1 - ε) (1 - ε) -
        w i (1 - ε) * jetGramMatrix w ε (1 - ε)) :=
    funext fun w ↦ jetPartialDeriv_jetAreaSq w i ε
  have he1 : DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ w i ε) z :=
    (contDiff_jetEntry i ε).differentiable (by simp) z
  have he2 : DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ w i (1 - ε)) z :=
    (contDiff_jetEntry i (1 - ε)).differentiable (by simp) z
  have hg1 : DifferentiableAt ℝ
      (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ jetGramMatrix w (1 - ε) (1 - ε)) z :=
    (contDiff_jetGramMatrix_entry (1 - ε) (1 - ε)).differentiable (by simp) z
  have hg2 : DifferentiableAt ℝ
      (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ jetGramMatrix w ε (1 - ε)) z :=
    (contDiff_jetGramMatrix_entry ε (1 - ε)).differentiable (by simp) z
  rw [jetPartialDeriv2_eq_jetPartialDeriv, hfun, jetPartialDeriv_const_mul,
    jetPartialDeriv_sub (he1.fun_mul hg1) (he2.fun_mul hg2), jetPartialDeriv_mul he1 hg1,
    jetPartialDeriv_mul he2 hg2, jetPartialDeriv_entry, jetPartialDeriv_entry,
    jetPartialDeriv_jetGramMatrix, jetPartialDeriv_jetGramMatrix]
  fin_cases ε <;> fin_cases η <;> simp [eq_comm] <;> split_ifs <;> ring

/-- First jet partial derivative of `jetAreaElement` at a full-rank 1-jet `z`. -/
theorem jetPartialDeriv_jetAreaElement {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv jetAreaElement z i ε =
      jetPartialDeriv jetAreaSq z i ε / (2 * jetAreaElement z) := by
  have hC : jetAreaElement z ≠ 0 := (jetAreaElement_pos hz).ne'
  have hdiff : DifferentiableAt ℝ (jetAreaElement : Matrix (Fin 3) (Fin 2) ℝ → ℝ) z :=
    (contDiffAt_jetAreaElement hz).differentiableAt (by simp)
  have hsq : jetAreaSq = fun w ↦ jetAreaElement w ^ 2 :=
    funext jetAreaSq_eq_sq_jetAreaElement
  have hderiv : jetPartialDeriv jetAreaSq z i ε =
      2 * jetAreaElement z * jetPartialDeriv jetAreaElement z i ε := by
    rw [hsq]; exact jetPartialDeriv_sq hdiff i ε
  rw [hderiv]
  field_simp [hC]

/-- Explicit first jet partial derivative of `matsumotoJetE b`. -/
theorem jetPartialDeriv_matsumotoJetE (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv (matsumotoJetE b) z i ε =
      2 * b ^ 2 * (-1 : ℝ) ^ (ε : ℕ) *
        (surfaceNormalCross z 0 *
            ((if i = 1 then z 2 (1 - ε) else 0) - (if i = 2 then z 1 (1 - ε) else 0)) +
          surfaceNormalCross z 1 *
            ((if i = 2 then z 0 (1 - ε) else 0) - (if i = 0 then z 2 (1 - ε) else 0))) := by
  have hfun : matsumotoJetE b =
      fun w ↦ b ^ 2 * (surfaceNormalCross w 0 ^ 2 + surfaceNormalCross w 1 ^ 2) :=
    funext (matsumotoJetE_apply b)
  have hd0 : DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 0) z :=
    (contDiff_surfaceNormalCross_coord 0).differentiable (by simp) z
  have hd1 : DifferentiableAt ℝ (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 1) z :=
    (contDiff_surfaceNormalCross_coord 1).differentiable (by simp) z
  rw [hfun, jetPartialDeriv_const_mul, jetPartialDeriv_add (hd0.fun_pow 2) (hd1.fun_pow 2),
    jetPartialDeriv_sq hd0, jetPartialDeriv_sq hd1,
    jetPartialDeriv_surfaceNormalCross_zero, jetPartialDeriv_surfaceNormalCross_one]
  ring

/-- Explicit second jet partial derivative of `matsumotoJetE b` in terms of `surfaceNormalCross`
and its first and second jet partials. -/
theorem jetPartialDeriv2_matsumotoJetE (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) :
    jetPartialDeriv2 (matsumotoJetE b) z i ε j η =
      2 * b ^ 2 *
        (jetPartialDeriv (fun w ↦ surfaceNormalCross w 0) z i ε *
            jetPartialDeriv (fun w ↦ surfaceNormalCross w 0) z j η +
          surfaceNormalCross z 0 *
            jetPartialDeriv2 (fun w ↦ surfaceNormalCross w 0) z i ε j η +
          jetPartialDeriv (fun w ↦ surfaceNormalCross w 1) z i ε *
            jetPartialDeriv (fun w ↦ surfaceNormalCross w 1) z j η +
          surfaceNormalCross z 1 *
            jetPartialDeriv2 (fun w ↦ surfaceNormalCross w 1) z i ε j η) := by
  have hfun : matsumotoJetE b =
      fun w ↦ b ^ 2 * (surfaceNormalCross w 0 ^ 2 + surfaceNormalCross w 1 ^ 2) :=
    funext (matsumotoJetE_apply b)
  have hc0 : ContDiffAt ℝ 2 (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 0) z :=
    (contDiff_surfaceNormalCross_coord 0).contDiffAt.of_le (by simp)
  have hc1 : ContDiffAt ℝ 2 (fun w : Matrix (Fin 3) (Fin 2) ℝ ↦ surfaceNormalCross w 1) z :=
    (contDiff_surfaceNormalCross_coord 1).contDiffAt.of_le (by simp)
  rw [hfun, jetPartialDeriv2_const_mul, jetPartialDeriv2_add (hc0.pow 2) (hc1.pow 2),
    jetPartialDeriv2_sq hc0, jetPartialDeriv2_sq hc1]
  ring

/-- Normal-orthogonality identity for `jetAreaSq`: contracting `∂C² / ∂z^i_ε` with the surface
normal vector vanishes identically. -/
theorem sum_jetPartialDeriv_jetAreaSq_mul_surfaceNormalCross (z : Matrix (Fin 3) (Fin 2) ℝ)
    (ε : Fin 2) :
    ∑ i : Fin 3, jetPartialDeriv jetAreaSq z i ε * surfaceNormalCross z i = 0 := by
  have hcol : ∀ δ : Fin 2, ∑ i : Fin 3, z i δ * surfaceNormalCross z i = 0 := by
    intro δ
    fin_cases δ
    · exact inner_surfaceNormalCross_col_zero z
    · exact inner_surfaceNormalCross_col_one z
  have hrew : ∀ i : Fin 3,
      jetPartialDeriv jetAreaSq z i ε * surfaceNormalCross z i =
        2 * jetGramMatrix z (1 - ε) (1 - ε) * (z i ε * surfaceNormalCross z i) -
          2 * jetGramMatrix z ε (1 - ε) * (z i (1 - ε) * surfaceNormalCross z i) := by
    intro i; rw [jetPartialDeriv_jetAreaSq]; ring
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol]
  ring

/-- Normal-orthogonality identity for `jetAreaElement`: contracting `∂C / ∂z^i_ε` with the surface
normal vector vanishes at every full-rank 1-jet `z`. -/
theorem sum_jetPartialDeriv_jetAreaElement_mul_surfaceNormalCross {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (ε : Fin 2) :
    ∑ i : Fin 3, jetPartialDeriv jetAreaElement z i ε * surfaceNormalCross z i = 0 := by
  have hrew : ∀ i : Fin 3,
      jetPartialDeriv jetAreaElement z i ε * surfaceNormalCross z i =
        (2 * jetAreaElement z)⁻¹ *
          (jetPartialDeriv jetAreaSq z i ε * surfaceNormalCross z i) := by
    intro i; rw [jetPartialDeriv_jetAreaElement hz]; ring
  simp_rw [hrew, ← Finset.mul_sum, sum_jetPartialDeriv_jetAreaSq_mul_surfaceNormalCross, mul_zero]

/-- Normal-orthogonality identity for `jetAreaElement` against any scalar multiple of
`surfaceNormalCross z`. -/
theorem sum_jetPartialDeriv_jetAreaElement_mul_smul_surfaceNormalCross
    {z : Matrix (Fin 3) (Fin 2) ℝ} (hz : Function.Injective z.mulVec) (c : ℝ) (ε : Fin 2) :
    ∑ i : Fin 3, jetPartialDeriv jetAreaElement z i ε * (c • surfaceNormalCross z) i = 0 := by
  have hrew : ∀ i : Fin 3,
      jetPartialDeriv jetAreaElement z i ε * (c • surfaceNormalCross z) i =
        c * (jetPartialDeriv jetAreaElement z i ε * surfaceNormalCross z i) := by
    intro i; simp [PiLp.smul_apply]; ring
  simp_rw [hrew, ← Finset.mul_sum,
    sum_jetPartialDeriv_jetAreaElement_mul_surfaceNormalCross hz, mul_zero]

/-- Contraction of `jetPartialDeriv2 jetAreaSq` against any vector `v` orthogonal to both columns
of `z`. -/
theorem sum_jetPartialDeriv2_jetAreaSq_mul_of_ortho {z : Matrix (Fin 3) (Fin 2) ℝ}
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv0 : ∑ i : Fin 3, z i 0 * v i = 0) (hv1 : ∑ i : Fin 3, z i 1 * v i = 0)
    (j : Fin 3) (ε η : Fin 2) :
    ∑ i : Fin 3, jetPartialDeriv2 jetAreaSq z i ε j η * v i =
      if ε = η then 2 * jetGramMatrix z (1 - ε) (1 - ε) * v j
      else -2 * jetGramMatrix z ε (1 - ε) * v j := by
  have hv : ∀ δ : Fin 2, ∑ i : Fin 3, z i δ * v i = 0 := by
    intro δ; fin_cases δ
    · exact hv0
    · exact hv1
  by_cases hεη : ε = η
  · simp only [hεη, ↓reduceIte, jetPartialDeriv2_jetAreaSq]
    have hrew : ∀ i : Fin 3,
        2 * ((if i = j then jetGramMatrix z (1 - η) (1 - η) else 0) -
          z i (1 - η) * z j (1 - η)) * v i =
          (if i = j then 2 * jetGramMatrix z (1 - η) (1 - η) * v i else 0) -
            (2 * z j (1 - η)) * (z i (1 - η) * v i) := by
      intro i; split_ifs <;> ring
    simp_rw [hrew]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, hv]
    ring
  · simp only [hεη, ↓reduceIte, jetPartialDeriv2_jetAreaSq]
    have hrew : ∀ i : Fin 3,
        2 * (2 * z i ε * z j (1 - ε) - z i (1 - ε) * z j ε -
          if i = j then jetGramMatrix z ε (1 - ε) else 0) * v i =
          (4 * z j (1 - ε)) * (z i ε * v i) - (2 * z j ε) * (z i (1 - ε) * v i) -
            (if i = j then 2 * jetGramMatrix z ε (1 - ε) * v i else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [hrew]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, hv]
    ring

/-- **Second-Derivative Identity for `C²`.** At every full-rank 1-jet `z`,
`∂²(C²) / (∂z^j_η ∂z^i_ε) = 2 (∂C / ∂z^i_ε)(∂C / ∂z^j_η) + 2 C (∂²C / (∂z^j_η ∂z^i_ε))`. -/
theorem jetPartialDeriv2_jetAreaSq_eq {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (i j : Fin 3) (ε η : Fin 2) :
    jetPartialDeriv2 jetAreaSq z i ε j η =
      2 * jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv jetAreaElement z j η +
        2 * jetAreaElement z * jetPartialDeriv2 jetAreaElement z i ε j η := by
  have hsq : jetAreaSq = fun w ↦ jetAreaElement w ^ 2 :=
    funext jetAreaSq_eq_sq_jetAreaElement
  rw [hsq]
  exact jetPartialDeriv2_sq ((contDiffAt_jetAreaElement hz).of_le (by simp)) i j ε η

end JetDerivatives

/-! ### 3. Second Jet Partial Derivative of `ℱ = 4 C³ / E` -/

section DensityHessian

private lemma jetPartialDeriv_kropinaJetDensity {b : ℝ} {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (hE : 0 < matsumotoJetE b z)
    (i : Fin 3) (ε : Fin 2) :
    jetPartialDeriv (kropinaJetDensity b) z i ε =
      12 * jetAreaElement z ^ 2 * jetPartialDeriv jetAreaElement z i ε / matsumotoJetE b z -
        4 * jetAreaElement z ^ 3 * jetPartialDeriv (matsumotoJetE b) z i ε /
          matsumotoJetE b z ^ 2 := by
  have hC : DifferentiableAt ℝ (jetAreaElement : Matrix (Fin 3) (Fin 2) ℝ → ℝ) z :=
    (contDiffAt_jetAreaElement hz).differentiableAt (by simp)
  have hEd : DifferentiableAt ℝ (matsumotoJetE b : Matrix (Fin 3) (Fin 2) ℝ → ℝ) z :=
    (contDiff_matsumotoJetE b).differentiable (by simp) z
  rw [kropinaJetDensity_def,
    jetPartialDeriv_div ((hC.fun_pow 3).const_mul 4) hEd hE.ne',
    jetPartialDeriv_const_mul, jetPartialDeriv_pow_three hC]
  field_simp [hE.ne']
  ring

/-- **Second Jet Partial Derivative of the Kropina Density `4 C³ / E`.** At every full-rank 1-jet
`z` with `0 < matsumotoJetE b z`, `∂²ℱ / (∂z^j_η ∂z^i_ε)` admits the exact five-term expansion
expressing `∂²C` in terms of `∂²(C²)`. -/
theorem jetPartialDeriv2_kropinaJetDensity (b : ℝ) {z : Matrix (Fin 3) (Fin 2) ℝ}
    (hz : Function.Injective z.mulVec) (hE : 0 < matsumotoJetE b z)
    (i j : Fin 3) (ε η : Fin 2) :
    jetPartialDeriv2 (kropinaJetDensity b) z i ε j η =
      8 * jetAreaElement z ^ 3 / matsumotoJetE b z ^ 3 *
        jetPartialDeriv (matsumotoJetE b) z i ε * jetPartialDeriv (matsumotoJetE b) z j η -
      12 * jetAreaElement z ^ 2 / matsumotoJetE b z ^ 2 *
        (jetPartialDeriv jetAreaElement z j η * jetPartialDeriv (matsumotoJetE b) z i ε +
          jetPartialDeriv (matsumotoJetE b) z j η * jetPartialDeriv jetAreaElement z i ε) -
      4 * jetAreaElement z ^ 3 / matsumotoJetE b z ^ 2 *
        jetPartialDeriv2 (matsumotoJetE b) z i ε j η +
      12 * jetAreaElement z / matsumotoJetE b z *
        jetPartialDeriv jetAreaElement z j η * jetPartialDeriv jetAreaElement z i ε +
      6 * jetAreaElement z / matsumotoJetE b z *
        jetPartialDeriv2 jetAreaSq z i ε j η := by
  have hev_det : ∀ᶠ w in 𝓝 z, 0 < (jetGramMatrix w).det :=
    contDiff_jetAreaSq.continuous.continuousAt.eventually (Ioi_mem_nhds (det_jetGramMatrix_pos hz))
  have hev_E : ∀ᶠ w in 𝓝 z, 0 < matsumotoJetE b w :=
    (contDiff_matsumotoJetE b).continuous.continuousAt.eventually (Ioi_mem_nhds hE)
  have hev : (fun w ↦ jetPartialDeriv (kropinaJetDensity b) w i ε) =ᶠ[𝓝 z]
      fun w ↦
        12 * jetAreaElement w ^ 2 * jetPartialDeriv jetAreaElement w i ε / matsumotoJetE b w -
          4 * jetAreaElement w ^ 3 * jetPartialDeriv (matsumotoJetE b) w i ε /
            matsumotoJetE b w ^ 2 := by
    filter_upwards [hev_det, hev_E] with w hw_det hw_E
    exact jetPartialDeriv_kropinaJetDensity ((det_jetGramMatrix_pos_iff w).mp hw_det) hw_E i ε
  have hC2 : ContDiffAt ℝ 2 (jetAreaElement : Matrix (Fin 3) (Fin 2) ℝ → ℝ) z :=
    (contDiffAt_jetAreaElement hz).of_le (by simp)
  have hE2 : ContDiffAt ℝ 2 (matsumotoJetE b : Matrix (Fin 3) (Fin 2) ℝ → ℝ) z :=
    (contDiff_matsumotoJetE b).contDiffAt.of_le (by simp)
  have hCd : DifferentiableAt ℝ (jetAreaElement : Matrix (Fin 3) (Fin 2) ℝ → ℝ) z :=
    hC2.differentiableAt two_ne_zero
  have hEd : DifferentiableAt ℝ (matsumotoJetE b : Matrix (Fin 3) (Fin 2) ℝ → ℝ) z :=
    hE2.differentiableAt two_ne_zero
  have hdC : DifferentiableAt ℝ (fun w ↦ jetPartialDeriv jetAreaElement w i ε) z :=
    differentiableAt_jetPartialDeriv_of_contDiffAt hC2 i ε
  have hdE : DifferentiableAt ℝ (fun w ↦ jetPartialDeriv (matsumotoJetE b) w i ε) z :=
    differentiableAt_jetPartialDeriv_of_contDiffAt hE2 i ε
  have hterm1 : DifferentiableAt ℝ
      (fun w ↦ 12 * jetAreaElement w ^ 2 * jetPartialDeriv jetAreaElement w i ε) z :=
    ((hCd.fun_pow 2).const_mul 12).fun_mul hdC
  have hterm2 : DifferentiableAt ℝ
      (fun w ↦ 4 * jetAreaElement w ^ 3 * jetPartialDeriv (matsumotoJetE b) w i ε) z :=
    ((hCd.fun_pow 3).const_mul 4).fun_mul hdE
  rw [jetPartialDeriv2_eq_jetPartialDeriv, jetPartialDeriv_congr_of_eventuallyEq hev,
    jetPartialDeriv_sub (differentiableAt_fun_div hterm1 hEd hE.ne')
      (differentiableAt_fun_div hterm2 (hEd.fun_pow 2) (pow_ne_zero 2 hE.ne')),
    jetPartialDeriv_div hterm1 hEd hE.ne',
    jetPartialDeriv_div hterm2 (hEd.fun_pow 2) (pow_ne_zero 2 hE.ne'),
    jetPartialDeriv_mul ((hCd.fun_pow 2).const_mul 12) hdC,
    jetPartialDeriv_const_mul, jetPartialDeriv_sq hCd,
    jetPartialDeriv_mul ((hCd.fun_pow 3).const_mul 4) hdE,
    jetPartialDeriv_const_mul, jetPartialDeriv_pow_three hCd,
    jetPartialDeriv_sq hEd]
  have hC2_id : jetPartialDeriv2 jetAreaSq z i ε j η =
      2 * jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv jetAreaElement z j η +
        2 * jetAreaElement z * jetPartialDeriv2 jetAreaElement z i ε j η :=
    jetPartialDeriv2_jetAreaSq_eq hz i j ε η
  rw [← jetPartialDeriv2_eq_jetPartialDeriv, ← jetPartialDeriv2_eq_jetPartialDeriv, hC2_id]
  field_simp [hE.ne']
  ring

end DensityHessian

/-! ### 4. General Minimal Surface PDE, Literal Equation Comparison, and Normal Contraction -/

section GeneralPDE

/-- The `(i, ε, j, η)` tensor coefficient in the repaired general minimal-surface PDE,
obtained by factoring `2 C / E³` out of `∂²ℱ / (∂z^j_η ∂z^i_ε)`. -/
noncomputable def kropinaPDECoeff (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) : ℝ :=
  -2 * jetAreaElement z ^ 2 * matsumotoJetE b z *
      jetPartialDeriv2 (matsumotoJetE b) z i ε j η +
    4 * jetAreaElement z ^ 2 * jetPartialDeriv (matsumotoJetE b) z i ε *
      jetPartialDeriv (matsumotoJetE b) z j η -
    6 * jetAreaElement z * matsumotoJetE b z *
      (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv (matsumotoJetE b) z j η +
        jetPartialDeriv (matsumotoJetE b) z i ε * jetPartialDeriv jetAreaElement z j η) +
    6 * matsumotoJetE b z ^ 2 * jetPartialDeriv jetAreaElement z i ε *
      jetPartialDeriv jetAreaElement z j η +
    3 * matsumotoJetE b z ^ 2 * jetPartialDeriv2 jetAreaSq z i ε j η

/-- Definitional formula for `kropinaPDECoeff`. -/
theorem kropinaPDECoeff_def (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε : Fin 2) :
    kropinaPDECoeff b z i j ε = fun η ↦
      -2 * jetAreaElement z ^ 2 * matsumotoJetE b z *
          jetPartialDeriv2 (matsumotoJetE b) z i ε j η +
        4 * jetAreaElement z ^ 2 * jetPartialDeriv (matsumotoJetE b) z i ε *
          jetPartialDeriv (matsumotoJetE b) z j η -
        6 * jetAreaElement z * matsumotoJetE b z *
          (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv (matsumotoJetE b) z j η +
            jetPartialDeriv (matsumotoJetE b) z i ε * jetPartialDeriv jetAreaElement z j η) +
        6 * matsumotoJetE b z ^ 2 * jetPartialDeriv jetAreaElement z i ε *
          jetPartialDeriv jetAreaElement z j η +
        3 * matsumotoJetE b z ^ 2 * jetPartialDeriv2 jetAreaSq z i ε j η := by rfl

/-- Pointwise evaluation of `kropinaPDECoeff`. -/
@[simp, grind =]
theorem kropinaPDECoeff_apply (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) :
    kropinaPDECoeff b z i j ε η =
      -2 * jetAreaElement z ^ 2 * matsumotoJetE b z *
          jetPartialDeriv2 (matsumotoJetE b) z i ε j η +
        4 * jetAreaElement z ^ 2 * jetPartialDeriv (matsumotoJetE b) z i ε *
          jetPartialDeriv (matsumotoJetE b) z j η -
        6 * jetAreaElement z * matsumotoJetE b z *
          (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv (matsumotoJetE b) z j η +
            jetPartialDeriv (matsumotoJetE b) z i ε * jetPartialDeriv jetAreaElement z j η) +
        6 * matsumotoJetE b z ^ 2 * jetPartialDeriv jetAreaElement z i ε *
          jetPartialDeriv jetAreaElement z j η +
        3 * matsumotoJetE b z ^ 2 * jetPartialDeriv2 jetAreaSq z i ε j η := by rfl

/-- The literal `(i, ε, j, η)` tensor coefficient printed in the source paper's Theorem 2.1,
which replaces `+ 6 E² C_{iε} C_{jη}` by `- 6 C E² C_{iε} C_{jη}`. -/
noncomputable def literalEq1Coeff (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) : ℝ :=
  -2 * jetAreaElement z ^ 2 * matsumotoJetE b z *
      jetPartialDeriv2 (matsumotoJetE b) z i ε j η +
    4 * jetAreaElement z ^ 2 * jetPartialDeriv (matsumotoJetE b) z i ε *
      jetPartialDeriv (matsumotoJetE b) z j η -
    6 * jetAreaElement z * matsumotoJetE b z *
      (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv (matsumotoJetE b) z j η +
        jetPartialDeriv (matsumotoJetE b) z i ε * jetPartialDeriv jetAreaElement z j η) -
    6 * jetAreaElement z * matsumotoJetE b z ^ 2 * jetPartialDeriv jetAreaElement z i ε *
      jetPartialDeriv jetAreaElement z j η +
    3 * matsumotoJetE b z ^ 2 * jetPartialDeriv2 jetAreaSq z i ε j η

/-- Definitional formula for `literalEq1Coeff`. -/
theorem literalEq1Coeff_def (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε : Fin 2) :
    literalEq1Coeff b z i j ε = fun η ↦
      -2 * jetAreaElement z ^ 2 * matsumotoJetE b z *
          jetPartialDeriv2 (matsumotoJetE b) z i ε j η +
        4 * jetAreaElement z ^ 2 * jetPartialDeriv (matsumotoJetE b) z i ε *
          jetPartialDeriv (matsumotoJetE b) z j η -
        6 * jetAreaElement z * matsumotoJetE b z *
          (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv (matsumotoJetE b) z j η +
            jetPartialDeriv (matsumotoJetE b) z i ε * jetPartialDeriv jetAreaElement z j η) -
        6 * jetAreaElement z * matsumotoJetE b z ^ 2 * jetPartialDeriv jetAreaElement z i ε *
          jetPartialDeriv jetAreaElement z j η +
        3 * matsumotoJetE b z ^ 2 * jetPartialDeriv2 jetAreaSq z i ε j η := by rfl

/-- Pointwise evaluation of `literalEq1Coeff`. -/
@[simp, grind =]
theorem literalEq1Coeff_apply (b : ℝ) (z : Matrix (Fin 3) (Fin 2) ℝ)
    (i j : Fin 3) (ε η : Fin 2) :
    literalEq1Coeff b z i j ε η =
      -2 * jetAreaElement z ^ 2 * matsumotoJetE b z *
          jetPartialDeriv2 (matsumotoJetE b) z i ε j η +
        4 * jetAreaElement z ^ 2 * jetPartialDeriv (matsumotoJetE b) z i ε *
          jetPartialDeriv (matsumotoJetE b) z j η -
        6 * jetAreaElement z * matsumotoJetE b z *
          (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv (matsumotoJetE b) z j η +
            jetPartialDeriv (matsumotoJetE b) z i ε * jetPartialDeriv jetAreaElement z j η) -
        6 * jetAreaElement z * matsumotoJetE b z ^ 2 * jetPartialDeriv jetAreaElement z i ε *
          jetPartialDeriv jetAreaElement z j η +
        3 * matsumotoJetE b z ^ 2 * jetPartialDeriv2 jetAreaSq z i ε j η := by rfl

/-- The exact left-hand side of the general minimal-surface PDE in three-dimensional Kropina
Minkowski space (repaired Theorem 2.1, contracting `partialDeriv2 φ x j ε η * v i` against
`kropinaPDECoeff`). -/
noncomputable def kropinaPDELHS (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
    partialDeriv2 φ x j ε η * v i * kropinaPDECoeff b (jacobianMatrix φ x) i j ε η

/-- Definitional formula for `kropinaPDELHS`. -/
theorem kropinaPDELHS_def (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    kropinaPDELHS b φ x = fun v ↦
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
        partialDeriv2 φ x j ε η * v i * kropinaPDECoeff b (jacobianMatrix φ x) i j ε η := by rfl

/-- Pointwise evaluation of `kropinaPDELHS`. -/
theorem kropinaPDELHS_apply (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3)) :
    kropinaPDELHS b φ x v =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
        partialDeriv2 φ x j ε η * v i * kropinaPDECoeff b (jacobianMatrix φ x) i j ε η := by rfl

/-- The literal left-hand side printed in the source paper's Theorem 2.1, contracting
`partialDeriv2 φ x j ε η * v i` against `literalEq1Coeff`. -/
noncomputable def literalEq1LHS (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
    partialDeriv2 φ x j ε η * v i * literalEq1Coeff b (jacobianMatrix φ x) i j ε η

/-- Definitional formula for `literalEq1LHS`. -/
theorem literalEq1LHS_def (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    literalEq1LHS b φ x = fun v ↦
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
        partialDeriv2 φ x j ε η * v i * literalEq1Coeff b (jacobianMatrix φ x) i j ε η := by rfl

/-- Pointwise evaluation of `literalEq1LHS`. -/
theorem literalEq1LHS_apply (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3)) :
    literalEq1LHS b φ x v =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
        partialDeriv2 φ x j ε η * v i * literalEq1Coeff b (jacobianMatrix φ x) i j ε η := by rfl

/-- Factoring the second-order contraction of `kropinaJetDensity b` in terms of `kropinaPDELHS`. -/
theorem sum_jetPartialDeriv2_kropinaJetDensity_eq_kropinaPDELHS {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hz : Function.Injective (jacobianMatrix φ x).mulVec)
    (hE : 0 < matsumotoJetE b (jacobianMatrix φ x)) (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, (∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      jetPartialDeriv2 (kropinaJetDensity b) (jacobianMatrix φ x) i ε j η *
        partialDeriv2 φ x j ε η) * v i =
      (2 * jetAreaElement (jacobianMatrix φ x) / matsumotoJetE b (jacobianMatrix φ x) ^ 3) *
        kropinaPDELHS b φ x v := by
  rw [kropinaPDELHS_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  rw [jetPartialDeriv2_kropinaJetDensity b hz hE i j ε η, kropinaPDECoeff_apply]
  field_simp [hE.ne']
  ring

/-- Exact proportionality between Shen mean curvature in `minkowskiKropina3 b` and
`kropinaPDELHS`. -/
theorem shenMeanCurvature_minkowskiKropina3_eq_kropinaPDELHS {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hz : Function.Injective (jacobianMatrix φ x).mulVec)
    (hE : 0 < matsumotoJetE b (jacobianMatrix φ x)) (v : EuclideanSpace ℝ (Fin 3)) :
    shenMeanCurvature (minkowskiKropina3 b) φ x v =
      (1 / (2 * jetAreaElement (jacobianMatrix φ x) ^ 2 *
        matsumotoJetE b (jacobianMatrix φ x) ^ 2)) * kropinaPDELHS b φ x v := by
  have hC : jetAreaElement (jacobianMatrix φ x) ≠ 0 := (jetAreaElement_pos hz).ne'
  rw [minkowskiShenMeanCurvature_minkowskiKropina3_eq hz hE v,
    minkowskiShenMeanCurvatureOfDensity_def, kropinaJetDensity_apply,
    sum_jetPartialDeriv2_kropinaJetDensity_eq_kropinaPDELHS hz hE v]
  field_simp [hC, hE.ne']
  ring

/-- **Repaired General Minimal Surface PDE (Theorem 2.1).** At an immersion point `x` with
`0 < matsumotoJetE b (jacobianMatrix φ x)`, `φ` is Shen minimal in `minkowskiKropina3 b` iff
`kropinaPDELHS b φ x v = 0` for every ambient vector `v`. -/
theorem theorem_2_1_minimal_iff {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ : IsImmersionAt φ x) (hE : 0 < matsumotoJetE b (jacobianMatrix φ x)) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b) φ x ↔
      ∀ v : EuclideanSpace ℝ (Fin 3), kropinaPDELHS b φ x v = 0 := by
  have hz : Function.Injective (jacobianMatrix φ x).mulVec :=
    (injective_fderiv_iff_injective_mulVec_jacobianMatrix φ x).mp hφ.2
  have hfac : 2 * jetAreaElement (jacobianMatrix φ x) /
      matsumotoJetE b (jacobianMatrix φ x) ^ 3 ≠ 0 := by
    have hC : 0 < jetAreaElement (jacobianMatrix φ x) := jetAreaElement_pos hz
    positivity
  rw [isShenMinimalImmersionAt_minkowskiKropina3_iff_sum hφ hE]
  refine forall_congr' fun v ↦ ?_
  rw [sum_jetPartialDeriv2_kropinaJetDensity_eq_kropinaPDELHS hz hE v, mul_eq_zero,
    or_iff_right hfac]

/-- **Normal-Direction General Minimal Surface PDE (Theorem 2.1).** At a `C^2` immersion point `x`
with `0 < matsumotoJetE b (jacobianMatrix φ x)` and any vector `v` transverse to the tangent plane,
`φ` is Shen minimal in `minkowskiKropina3 b` iff `kropinaPDELHS b φ x v = 0`. -/
theorem theorem_2_1_minimal_iff_normal {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hφ2 : ContDiffAt ℝ 2 φ x) (hz : Function.Injective (jacobianMatrix φ x).mulVec)
    (hE : 0 < matsumotoJetE b (jacobianMatrix φ x)) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ⟪v, surfaceNormalCross (jacobianMatrix φ x)⟫ ≠ 0) :
    IsShenMinimalImmersionAt (minkowskiKropina3 b) φ x ↔ kropinaPDELHS b φ x v = 0 := by
  have hfac : 2 * jetAreaElement (jacobianMatrix φ x) /
      matsumotoJetE b (jacobianMatrix φ x) ^ 3 ≠ 0 := by
    have hC : 0 < jetAreaElement (jacobianMatrix φ x) := jetAreaElement_pos hz
    positivity
  rw [isShenMinimalImmersionAt_minkowskiKropina3_iff_normal_sum hφ2 hz hE hv,
    sum_jetPartialDeriv2_kropinaJetDensity_eq_kropinaPDELHS hz hE v, mul_eq_zero,
    or_iff_right hfac]

/-- **Factored Contraction Formula for `kropinaPDELHS`.** Whenever `∑ i, (∂C / ∂z^i_ε) v^i = 0` for
every `ε` (in particular, along any scalar multiple of `surfaceNormalCross`), the `C_i * C_j` and
`C_i * E_j` contractions drop out and `kropinaPDELHS` separates into four explicit terms. -/
theorem kropinaPDELHS_eq_of_dC_v_zero {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 3)}
    (hdC : ∀ ε : Fin 2, ∑ i : Fin 3,
      jetPartialDeriv jetAreaElement (jacobianMatrix φ x) i ε * v i = 0) :
    let z := jacobianMatrix φ x
    let C := jetAreaElement z
    let E := matsumotoJetE b z
    kropinaPDELHS b φ x v =
      -2 * C ^ 2 * E * (∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
          jetPartialDeriv2 (matsumotoJetE b) z i ε j η * partialDeriv2 φ x j ε η * v i) +
      4 * C ^ 2 * (∑ ε : Fin 2,
          (∑ i : Fin 3, jetPartialDeriv (matsumotoJetE b) z i ε * v i) *
          (∑ j : Fin 3, ∑ η : Fin 2,
            jetPartialDeriv (matsumotoJetE b) z j η * partialDeriv2 φ x j ε η)) -
      6 * C * E * (∑ ε : Fin 2,
          (∑ i : Fin 3, jetPartialDeriv (matsumotoJetE b) z i ε * v i) *
          (∑ j : Fin 3, ∑ η : Fin 2,
            jetPartialDeriv jetAreaElement z j η * partialDeriv2 φ x j ε η)) +
      3 * E ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
          jetPartialDeriv2 jetAreaSq z i ε j η * partialDeriv2 φ x j ε η * v i) := by
  intro z C E
  have hzero1 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      partialDeriv2 φ x j ε η * v i *
        (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv (matsumotoJetE b) z j η) = 0 := by
    rw [sum_contraction_factor]
    simp only [z, hdC, zero_mul, Finset.sum_const_zero]
  have hzero2 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      partialDeriv2 φ x j ε η * v i *
        (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv jetAreaElement z j η) = 0 := by
    rw [sum_contraction_factor]
    simp only [z, hdC, zero_mul, Finset.sum_const_zero]
  have hfacEE := sum_contraction_factor
    (fun i ε ↦ jetPartialDeriv (matsumotoJetE b) z i ε)
    (fun j η ↦ jetPartialDeriv (matsumotoJetE b) z j η) (partialDeriv2 φ x) v
  have hfacEC := sum_contraction_factor
    (fun i ε ↦ jetPartialDeriv (matsumotoJetE b) z i ε)
    (fun j η ↦ jetPartialDeriv jetAreaElement z j η) (partialDeriv2 φ x) v
  have hexp : ∀ i j : Fin 3, ∀ ε η : Fin 2,
      partialDeriv2 φ x j ε η * v i * kropinaPDECoeff b z i j ε η =
        (-2 * C ^ 2 * E) *
            (jetPartialDeriv2 (matsumotoJetE b) z i ε j η * partialDeriv2 φ x j ε η * v i) +
          (4 * C ^ 2) * (partialDeriv2 φ x j ε η * v i *
            (jetPartialDeriv (matsumotoJetE b) z i ε *
              jetPartialDeriv (matsumotoJetE b) z j η)) -
          (6 * C * E) * (partialDeriv2 φ x j ε η * v i *
            (jetPartialDeriv jetAreaElement z i ε *
              jetPartialDeriv (matsumotoJetE b) z j η)) -
          (6 * C * E) * (partialDeriv2 φ x j ε η * v i *
            (jetPartialDeriv (matsumotoJetE b) z i ε *
              jetPartialDeriv jetAreaElement z j η)) +
          (6 * E ^ 2) * (partialDeriv2 φ x j ε η * v i *
            (jetPartialDeriv jetAreaElement z i ε *
              jetPartialDeriv jetAreaElement z j η)) +
          (3 * E ^ 2) *
            (jetPartialDeriv2 jetAreaSq z i ε j η * partialDeriv2 φ x j ε η * v i) := by
    intro i j ε η
    rw [kropinaPDECoeff_apply]
    ring
  rw [kropinaPDELHS_apply]
  change ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      partialDeriv2 φ x j ε η * v i * kropinaPDECoeff b z i j ε η = _
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hzero1, hzero2, hfacEE, hfacEC]
  ring

/-- Exact difference between the repaired PDE left-hand side `kropinaPDELHS` and the source
paper's literal `literalEq1LHS`. -/
theorem kropinaPDELHS_sub_literalEq1LHS (b : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 3)) :
    let z := jacobianMatrix φ x
    let C := jetAreaElement z
    let E := matsumotoJetE b z
    kropinaPDELHS b φ x v - literalEq1LHS b φ x v =
      6 * (C + 1) * E ^ 2 * ∑ ε : Fin 2,
        (∑ i : Fin 3, jetPartialDeriv jetAreaElement z i ε * v i) *
        (∑ j : Fin 3, ∑ η : Fin 2,
          jetPartialDeriv jetAreaElement z j η * partialDeriv2 φ x j ε η) := by
  intro z C E
  rw [kropinaPDELHS_apply, literalEq1LHS_apply]
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      partialDeriv2 φ x j ε η * v i * kropinaPDECoeff b z i j ε η) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
      partialDeriv2 φ x j ε η * v i * literalEq1Coeff b z i j ε η) = _
  simp only [← Finset.sum_sub_distrib]
  have hdiff : ∀ i j : Fin 3, ∀ ε η : Fin 2,
      partialDeriv2 φ x j ε η * v i * kropinaPDECoeff b z i j ε η -
        partialDeriv2 φ x j ε η * v i * literalEq1Coeff b z i j ε η =
      (6 * (C + 1) * E ^ 2) *
        (partialDeriv2 φ x j ε η * v i *
          (jetPartialDeriv jetAreaElement z i ε * jetPartialDeriv jetAreaElement z j η)) := by
    intro i j ε η
    rw [kropinaPDECoeff_apply, literalEq1Coeff_apply]
    ring
  simp_rw [hdiff, ← Finset.mul_sum]
  rw [sum_contraction_factor]

/-- Whenever `∑ i, (∂C / ∂z^i_ε) v^i = 0` for all `ε`, the literal equation agrees with the
repaired PDE. -/
theorem literalEq1LHS_eq_kropinaPDELHS_of_dC_v_zero {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 3)}
    (hdC : ∀ ε : Fin 2, ∑ i : Fin 3,
      jetPartialDeriv jetAreaElement (jacobianMatrix φ x) i ε * v i = 0) :
    literalEq1LHS b φ x v = kropinaPDELHS b φ x v := by
  have h := kropinaPDELHS_sub_literalEq1LHS b φ x v
  simp only [hdC, zero_mul, Finset.sum_const_zero, mul_zero] at h
  linarith

/-- Along any scalar multiple of `surfaceNormalCross (jacobianMatrix φ x)`, the literal equation
agrees with the repaired PDE. -/
theorem literalEq1LHS_eq_kropinaPDELHS_of_smul_normal {b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 2)}
    (hz : Function.Injective (jacobianMatrix φ x).mulVec) (c : ℝ) :
    literalEq1LHS b φ x (c • surfaceNormalCross (jacobianMatrix φ x)) =
      kropinaPDELHS b φ x (c • surfaceNormalCross (jacobianMatrix φ x)) :=
  literalEq1LHS_eq_kropinaPDELHS_of_dC_v_zero
    (sum_jetPartialDeriv_jetAreaElement_mul_smul_surfaceNormalCross hz c)

end GeneralPDE

/-! ### 5. Concrete Minimal-Cone Counterexample Disproving Literal `(eq1)` -/

section Counterexample

private noncomputable def coneMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![x 0 / Real.sqrt 2 * Real.cos (x 1), x 0 / Real.sqrt 2 * Real.sin (x 1), x 0]

private lemma coneMap_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coneMap x 0 = x 0 / Real.sqrt 2 * Real.cos (x 1) := rfl

private lemma coneMap_one (x : EuclideanSpace ℝ (Fin 2)) :
    coneMap x 1 = x 0 / Real.sqrt 2 * Real.sin (x 1) := rfl

private lemma coneMap_two (x : EuclideanSpace ℝ (Fin 2)) :
    coneMap x 2 = x 0 := rfl

private lemma contDiff_coord2 (k : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff

private lemma contDiff_coneMap : ContDiff ℝ ∞ coneMap := by
  have hcomp : coneMap = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap ∘
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        ![x 0 / Real.sqrt 2 * Real.cos (x 1), x 0 / Real.sqrt 2 * Real.sin (x 1), x 0] := rfl
  rw [hcomp]
  refine ContinuousLinearMap.contDiff _ |>.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (((contDiff_coord2 0).div_const (Real.sqrt 2)).mul
      (Real.contDiff_cos.comp (contDiff_coord2 1)))
  · exact (((contDiff_coord2 0).div_const (Real.sqrt 2)).mul
      (Real.contDiff_sin.comp (contDiff_coord2 1)))
  · exact contDiff_coord2 0

private lemma coneMap_partialDeriv_0 (x : EuclideanSpace ℝ (Fin 2)) (ε : Fin 2) :
    partialDeriv (fun y ↦ coneMap y 0) x ε =
      if ε = 0 then Real.cos (x 1) / Real.sqrt 2
      else -(x 0 / Real.sqrt 2 * Real.sin (x 1)) := by
  have hd : DifferentiableAt ℝ (fun y ↦ coneMap y 0) x :=
    (((contDiff_coord2 0).div_const (Real.sqrt 2)).mul
      (Real.contDiff_cos.comp (contDiff_coord2 1))).differentiable (by simp) x
  rw [partialDeriv_eq_deriv_line hd]
  fin_cases ε
  · simp only [Fin.zero_eta, ↓reduceIte, coneMap_zero, PiLp.add_apply, PiLp.smul_apply,
      euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, Fin.isValue,
      one_ne_zero]
    have h : HasDerivAt (fun t : ℝ ↦ (x 0 + t) / Real.sqrt 2 * Real.cos (x 1))
        (1 / Real.sqrt 2 * Real.cos (x 1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).div_const (Real.sqrt 2)).mul_const _
    rw [h.deriv]; ring
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, coneMap_zero, PiLp.add_apply,
      PiLp.smul_apply, euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_ne_one]
    have h : HasDerivAt (fun t : ℝ ↦ x 0 / Real.sqrt 2 * Real.cos (x 1 + t))
        (x 0 / Real.sqrt 2 * (-Real.sin (x 1 + 0) * 1)) 0 :=
      (Real.hasDerivAt_cos (x 1 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 1)) |>.const_mul
        (x 0 / Real.sqrt 2)
    rw [h.deriv]; simp

private lemma coneMap_partialDeriv_1 (x : EuclideanSpace ℝ (Fin 2)) (ε : Fin 2) :
    partialDeriv (fun y ↦ coneMap y 1) x ε =
      if ε = 0 then Real.sin (x 1) / Real.sqrt 2
      else x 0 / Real.sqrt 2 * Real.cos (x 1) := by
  have hd : DifferentiableAt ℝ (fun y ↦ coneMap y 1) x :=
    (((contDiff_coord2 0).div_const (Real.sqrt 2)).mul
      (Real.contDiff_sin.comp (contDiff_coord2 1))).differentiable (by simp) x
  rw [partialDeriv_eq_deriv_line hd]
  fin_cases ε
  · simp only [Fin.zero_eta, ↓reduceIte, coneMap_one, PiLp.add_apply, PiLp.smul_apply,
      euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, Fin.isValue,
      one_ne_zero]
    have h : HasDerivAt (fun t : ℝ ↦ (x 0 + t) / Real.sqrt 2 * Real.sin (x 1))
        (1 / Real.sqrt 2 * Real.sin (x 1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).div_const (Real.sqrt 2)).mul_const _
    rw [h.deriv]; ring
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, coneMap_one, PiLp.add_apply,
      PiLp.smul_apply, euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero,
      zero_ne_one]
    have h : HasDerivAt (fun t : ℝ ↦ x 0 / Real.sqrt 2 * Real.sin (x 1 + t))
        (x 0 / Real.sqrt 2 * (Real.cos (x 1 + 0) * 1)) 0 :=
      (Real.hasDerivAt_sin (x 1 + 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 1)) |>.const_mul
        (x 0 / Real.sqrt 2)
    rw [h.deriv]; simp

private lemma coneMap_partialDeriv_2 (x : EuclideanSpace ℝ (Fin 2)) (ε : Fin 2) :
    partialDeriv (fun y ↦ coneMap y 2) x ε = if ε = 0 then 1 else 0 := by
  have hd : DifferentiableAt ℝ (fun y ↦ coneMap y 2) x :=
    (contDiff_coord2 0).differentiable (by simp) x
  rw [partialDeriv_eq_deriv_line hd]
  fin_cases ε
  · simp only [Fin.zero_eta, ↓reduceIte, coneMap_two, PiLp.add_apply, PiLp.smul_apply,
      euclideanSpace_single_apply, smul_eq_mul, mul_one, Fin.isValue]
    have h : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    exact h.deriv
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, coneMap_two, PiLp.add_apply,
      PiLp.smul_apply, euclideanSpace_single_apply, smul_eq_mul, mul_zero, add_zero, zero_ne_one]
    simp

private noncomputable def coneBasePt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

private lemma coneMap_jacobian_at_base :
    jacobianMatrix coneMap coneBasePt =
      ![![1 / Real.sqrt 2, 0], ![0, 1 / Real.sqrt 2], ![1, 0]] := by
  have hd : DifferentiableAt ℝ coneMap coneBasePt :=
    contDiff_coneMap.differentiable (by simp) coneBasePt
  ext i ε
  rw [jacobianMatrix_eq_partialDeriv hd]
  fin_cases i
  · change partialDeriv (fun z ↦ coneMap z 0) coneBasePt ε = _
    rw [coneMap_partialDeriv_0]
    fin_cases ε <;> simp [coneBasePt]
  · change partialDeriv (fun z ↦ coneMap z 1) coneBasePt ε = _
    rw [coneMap_partialDeriv_1]
    fin_cases ε <;> simp [coneBasePt]
  · change partialDeriv (fun z ↦ coneMap z 2) coneBasePt ε = _
    rw [coneMap_partialDeriv_2]
    fin_cases ε <;> simp

private lemma coneMap_partialDeriv2_at_base (j : Fin 3) (ε η : Fin 2) :
    partialDeriv2 coneMap coneBasePt j ε η =
      if j = 0 ∧ ε = 1 ∧ η = 1 then -(1 / Real.sqrt 2)
      else if j = 1 ∧ ε ≠ η then 1 / Real.sqrt 2
      else 0 := by
  have hcd : ContDiffAt ℝ 2 coneMap coneBasePt :=
    contDiff_coneMap.contDiffAt.of_le (by simp)
  rw [← partialDeriv_partialDeriv_eq_partialDeriv2 hcd]
  fin_cases j
  · change partialDeriv (fun y ↦ partialDeriv (fun z ↦ coneMap z 0) y ε) coneBasePt η =
      if (0 : Fin 3) = 0 ∧ ε = 1 ∧ η = 1 then -(1 / Real.sqrt 2)
      else if (0 : Fin 3) = 1 ∧ ε ≠ η then 1 / Real.sqrt 2 else 0
    simp_rw [coneMap_partialDeriv_0]
    fin_cases ε
    · have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.cos (y 1) / Real.sqrt 2) coneBasePt :=
        ((Real.contDiff_cos.comp (contDiff_coord2 1)).div_const _).differentiable (by simp) _
      simp only [Fin.zero_eta, ↓reduceIte]
      rw [partialDeriv_eq_deriv_line hd]
      fin_cases η
      · simp [coneBasePt]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          euclideanSpace_single_apply, smul_eq_mul, mul_one, ↓reduceIte, coneBasePt,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
        have h : HasDerivAt (fun t : ℝ ↦ Real.cos t / Real.sqrt 2)
            (-Real.sin 0 / Real.sqrt 2) 0 :=
          (Real.hasDerivAt_cos 0).div_const (Real.sqrt 2)
        rw [h.deriv]; simp
    · have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          -(y 0 / Real.sqrt 2 * Real.sin (y 1))) coneBasePt :=
        (((contDiff_coord2 0).div_const _).mul
          (Real.contDiff_sin.comp (contDiff_coord2 1))).neg.differentiable (by simp) _
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [partialDeriv_eq_deriv_line hd]
      fin_cases η
      · simp [coneBasePt]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ↓reduceIte,
          zero_ne_one, coneBasePt, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, and_self]
        have h : HasDerivAt (fun t : ℝ ↦ -(1 / Real.sqrt 2 * Real.sin t))
            (-(1 / Real.sqrt 2 * Real.cos 0)) 0 :=
          ((Real.hasDerivAt_sin 0).const_mul (1 / Real.sqrt 2)).neg
        rw [h.deriv]; simp
  · change partialDeriv (fun y ↦ partialDeriv (fun z ↦ coneMap z 1) y ε) coneBasePt η =
      if (1 : Fin 3) = 0 ∧ ε = 1 ∧ η = 1 then -(1 / Real.sqrt 2)
      else if (1 : Fin 3) = 1 ∧ ε ≠ η then 1 / Real.sqrt 2 else 0
    simp_rw [coneMap_partialDeriv_1]
    fin_cases ε
    · have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.sin (y 1) / Real.sqrt 2) coneBasePt :=
        ((Real.contDiff_sin.comp (contDiff_coord2 1)).div_const _).differentiable (by simp) _
      simp only [Fin.zero_eta, ↓reduceIte]
      rw [partialDeriv_eq_deriv_line hd]
      fin_cases η
      · simp [coneBasePt]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          euclideanSpace_single_apply, smul_eq_mul, mul_one, ↓reduceIte, coneBasePt,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, zero_ne_one]
        have h : HasDerivAt (fun t : ℝ ↦ Real.sin t / Real.sqrt 2)
            (Real.cos 0 / Real.sqrt 2) 0 :=
          (Real.hasDerivAt_sin 0).div_const (Real.sqrt 2)
        rw [h.deriv]; simp
    · have hd : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          y 0 / Real.sqrt 2 * Real.cos (y 1)) coneBasePt :=
        (((contDiff_coord2 0).div_const _).mul
          (Real.contDiff_cos.comp (contDiff_coord2 1))).differentiable (by simp) _
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [partialDeriv_eq_deriv_line hd]
      fin_cases η
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ↓reduceIte,
          one_ne_zero, coneBasePt, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero]
        have h : HasDerivAt (fun t : ℝ ↦ (1 + t) / Real.sqrt 2) (1 / Real.sqrt 2) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add 1).div_const (Real.sqrt 2)
        rw [h.deriv]; simp
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
          euclideanSpace_single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ↓reduceIte,
          zero_ne_one, coneBasePt, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
        have h : HasDerivAt (fun t : ℝ ↦ 1 / Real.sqrt 2 * Real.cos t)
            (1 / Real.sqrt 2 * (-Real.sin 0)) 0 :=
          (Real.hasDerivAt_cos 0).const_mul (1 / Real.sqrt 2)
        rw [h.deriv]; simp
  · change partialDeriv (fun y ↦ partialDeriv (fun z ↦ coneMap z 2) y ε) coneBasePt η =
      if (2 : Fin 3) = 0 ∧ ε = 1 ∧ η = 1 then -(1 / Real.sqrt 2)
      else if (2 : Fin 3) = 1 ∧ ε ≠ η then 1 / Real.sqrt 2 else 0
    simp_rw [coneMap_partialDeriv_2]
    fin_cases ε <;> fin_cases η <;> simp [partialDeriv_apply]

/-- **Counterexample Disproving the Literal Equation `(eq1)`.** For every `b > 0`, the open
circular cone `φ(x) = (x₀ / √2 cos x₁, x₀ / √2 sin x₁, x₀)` is a smooth Shen minimal immersion
at `x₀ = (1, 0)` with `0 < matsumotoJetE b (jacobianMatrix φ x₀)`, satisfying `kropinaPDELHS = 0`
for every ambient vector, yet `literalEq1LHS b φ x₀ v₀ ≠ 0` for the tangent vector
`v₀ = ∂φ / ∂x⁰ (x₀)`. -/
theorem literalEq1_counterexample {b : ℝ} (hb : 0 < b) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
      (x₀ : EuclideanSpace ℝ (Fin 2)) (v₀ : EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ φ ∧
      IsImmersionAt φ x₀ ∧
      0 < matsumotoJetE b (jacobianMatrix φ x₀) ∧
      IsShenMinimalImmersionAt (minkowskiKropina3 b) φ x₀ ∧
      kropinaPDELHS b φ x₀ v₀ = 0 ∧
      literalEq1LHS b φ x₀ v₀ ≠ 0 := by
  set z₀ : Matrix (Fin 3) (Fin 2) ℝ := jacobianMatrix coneMap coneBasePt
  set v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ z₀ i 0
  have hz₀_eq : z₀ = ![![1 / Real.sqrt 2, 0], ![0, 1 / Real.sqrt 2], ![1, 0]] :=
    coneMap_jacobian_at_base
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hG00 : jetGramMatrix z₀ 0 0 = 3 / 2 := by
    rw [jetGramMatrix_apply, Fin.sum_univ_three, hz₀_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hsq2_ne]; nlinarith [hsq2]
  have hG01 : jetGramMatrix z₀ 0 1 = 0 := by
    rw [jetGramMatrix_apply, Fin.sum_univ_three, hz₀_eq]; simp
  have hG10 : jetGramMatrix z₀ 1 0 = 0 := by
    rw [jetGramMatrix_apply, Fin.sum_univ_three, hz₀_eq]; simp
  have hG11 : jetGramMatrix z₀ 1 1 = 1 / 2 := by
    rw [jetGramMatrix_apply, Fin.sum_univ_three, hz₀_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hsq2_ne]; nlinarith [hsq2]
  have hdet : (jetGramMatrix z₀).det = 3 / 4 := by
    rw [Matrix.det_fin_two, hG00, hG01, hG10, hG11]; ring
  have hz : Function.Injective z₀.mulVec :=
    (det_jetGramMatrix_pos_iff z₀).mp (by rw [hdet]; norm_num)
  have himm : IsImmersionAt coneMap coneBasePt :=
    ⟨contDiff_coneMap.differentiable (by simp) coneBasePt,
      (injective_fderiv_iff_injective_mulVec_jacobianMatrix coneMap coneBasePt).mpr hz⟩
  have hn0 : surfaceNormalCross z₀ 0 = -(1 / Real.sqrt 2) := by
    rw [surfaceNormalCross_zero, hz₀_eq]; simp
  have hn1 : surfaceNormalCross z₀ 1 = 0 := by
    rw [surfaceNormalCross_one, hz₀_eq]; simp
  have hn2 : surfaceNormalCross z₀ 2 = 1 / 2 := by
    rw [surfaceNormalCross_two, hz₀_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hsq2_ne]; nlinarith [hsq2]
  have hE_eq : matsumotoJetE b z₀ = b ^ 2 / 2 := by
    rw [matsumotoJetE_apply, hn0, hn1]
    field_simp [hsq2_ne]; nlinarith [hsq2]
  have hE_pos : 0 < matsumotoJetE b z₀ := by rw [hE_eq]; positivity
  have hC_pos : 0 < jetAreaElement z₀ := jetAreaElement_pos hz
  have hC_sq : jetAreaElement z₀ ^ 2 = 3 / 4 := by
    rw [sq_jetAreaElement, hdet]
  set n₀ : EuclideanSpace ℝ (Fin 3) := surfaceNormalCross z₀
  have hn_inner : ⟪n₀, n₀⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq, norm_sq_surfaceNormalCross_eq_det_jetGramMatrix, hdet]
    norm_num
  have hmin : IsShenMinimalImmersionAt (minkowskiKropina3 b) coneMap coneBasePt := by
    rw [theorem_2_1_minimal_iff_normal (contDiff_coneMap.contDiffAt.of_le (by simp))
      hz hE_pos hn_inner]
    rw [kropinaPDELHS_eq_of_dC_v_zero
      (sum_jetPartialDeriv_jetAreaElement_mul_surfaceNormalCross hz)]
    have hT1 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
        jetPartialDeriv2 (matsumotoJetE b) z₀ i ε j η *
          partialDeriv2 coneMap coneBasePt j ε η * n₀ i = 2 * b ^ 2 := by
      simp_rw [jetPartialDeriv2_matsumotoJetE, jetPartialDeriv_surfaceNormalCross_zero,
        jetPartialDeriv_surfaceNormalCross_one, jetPartialDeriv2_surfaceNormalCross_zero,
        jetPartialDeriv2_surfaceNormalCross_one, coneMap_partialDeriv2_at_base]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, n₀, hn0, hn1, hn2]
      simp only [hz₀_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      norm_num
      field_simp [hsq2_ne]
      nlinarith [hsq2]
    have hT2 : ∑ ε : Fin 2,
        (∑ i : Fin 3, jetPartialDeriv (matsumotoJetE b) z₀ i ε * n₀ i) *
        (∑ j : Fin 3, ∑ η : Fin 2,
          jetPartialDeriv (matsumotoJetE b) z₀ j η * partialDeriv2 coneMap coneBasePt j ε η) =
        b ^ 4 / 2 := by
      simp_rw [jetPartialDeriv_matsumotoJetE, coneMap_partialDeriv2_at_base]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, n₀, hn0, hn1, hn2]
      simp only [hz₀_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      norm_num
      field_simp [hsq2_ne]
      nlinarith [hsq2]
    have hT3 : ∑ ε : Fin 2,
        (∑ i : Fin 3, jetPartialDeriv (matsumotoJetE b) z₀ i ε * n₀ i) *
        (∑ j : Fin 3, ∑ η : Fin 2,
          jetPartialDeriv jetAreaElement z₀ j η * partialDeriv2 coneMap coneBasePt j ε η) =
        b ^ 2 * (3 / 4) / (2 * jetAreaElement z₀) := by
      simp_rw [jetPartialDeriv_matsumotoJetE, jetPartialDeriv_jetAreaElement hz,
        jetPartialDeriv_jetAreaSq, coneMap_partialDeriv2_at_base]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, sub_zero, sub_self, n₀, hn0, hn1, hn2,
        hG00, hG01, hG10, hG11]
      have hC_ne : jetAreaElement z₀ ≠ 0 := hC_pos.ne'
      generalize jetAreaElement z₀ = C at hC_ne ⊢
      simp only [hz₀_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      norm_num
      have hsq2_4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith [hsq2]
      field_simp [hsq2_ne, hC_ne]
      nlinarith [hsq2, hsq2_4]
    have hT4 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ ε : Fin 2, ∑ η : Fin 2,
        jetPartialDeriv2 jetAreaSq z₀ i ε j η *
          partialDeriv2 coneMap coneBasePt j ε η * n₀ i = 3 / 2 := by
      simp_rw [jetPartialDeriv2_jetAreaSq, coneMap_partialDeriv2_at_base]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, sub_zero, sub_self, n₀, hn0, hn1, hn2,
        hG00, hG01, hG10, hG11]
      simp only [hz₀_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      norm_num
      field_simp [hsq2_ne]
      nlinarith [hsq2]
    change -2 * jetAreaElement z₀ ^ 2 * matsumotoJetE b z₀ *
        (∑ i, ∑ j, ∑ ε, ∑ η, jetPartialDeriv2 (matsumotoJetE b) z₀ i ε j η *
          partialDeriv2 coneMap coneBasePt j ε η * n₀ i) +
      4 * jetAreaElement z₀ ^ 2 *
        (∑ ε, (∑ i, jetPartialDeriv (matsumotoJetE b) z₀ i ε * n₀ i) *
          (∑ j, ∑ η, jetPartialDeriv (matsumotoJetE b) z₀ j η *
            partialDeriv2 coneMap coneBasePt j ε η)) -
      6 * jetAreaElement z₀ * matsumotoJetE b z₀ *
        (∑ ε, (∑ i, jetPartialDeriv (matsumotoJetE b) z₀ i ε * n₀ i) *
          (∑ j, ∑ η, jetPartialDeriv jetAreaElement z₀ j η *
            partialDeriv2 coneMap coneBasePt j ε η)) +
      3 * matsumotoJetE b z₀ ^ 2 *
        (∑ i, ∑ j, ∑ ε, ∑ η, jetPartialDeriv2 jetAreaSq z₀ i ε j η *
          partialDeriv2 coneMap coneBasePt j ε η * n₀ i) = 0
    rw [hT1, hT2, hT3, hT4, hC_sq, hE_eq]
    field_simp [hC_pos.ne']
    ring
  have hpde0 : kropinaPDELHS b coneMap coneBasePt v₀ = 0 :=
    (theorem_2_1_minimal_iff himm hE_pos).mp hmin v₀
  have hlit_ne : literalEq1LHS b coneMap coneBasePt v₀ ≠ 0 := by
    have hsub := kropinaPDELHS_sub_literalEq1LHS b coneMap coneBasePt v₀
    have hdC_v0 : ∀ ε : Fin 2, ∑ i : Fin 3, jetPartialDeriv jetAreaElement z₀ i ε * v₀ i =
        if ε = 0 then jetAreaElement z₀ else 0 := by
      intro ε
      simpa only [v₀, WithLp.ofLp_toLp] using
        (isRightGLEquivariant_jetAreaElement z₀).sum_jetPartialDeriv_mul
          ((contDiffAt_jetAreaElement hz).differentiableAt (by simp)) ε 0
    have hdC_phi : ∑ j : Fin 3, ∑ η : Fin 2,
        jetPartialDeriv jetAreaElement z₀ j η * partialDeriv2 coneMap coneBasePt j 0 η =
        (3 / 4) / jetAreaElement z₀ := by
      simp_rw [jetPartialDeriv_jetAreaElement hz, jetPartialDeriv_jetAreaSq,
        coneMap_partialDeriv2_at_base]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, sub_zero, sub_self, hG00, hG01, hG10, hG11]
      have hC_ne : jetAreaElement z₀ ≠ 0 := hC_pos.ne'
      generalize jetAreaElement z₀ = C at hC_ne ⊢
      simp only [hz₀_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      norm_num
      field_simp [hsq2_ne, hC_ne]
      nlinarith [hsq2]
    have hdiff_pos : 0 < kropinaPDELHS b coneMap coneBasePt v₀ -
        literalEq1LHS b coneMap coneBasePt v₀ := by
      rw [hsub]
      change 0 < 6 * (jetAreaElement z₀ + 1) * matsumotoJetE b z₀ ^ 2 *
        ∑ ε : Fin 2, (∑ i : Fin 3, jetPartialDeriv jetAreaElement z₀ i ε * v₀ i) *
          (∑ j : Fin 3, ∑ η : Fin 2,
            jetPartialDeriv jetAreaElement z₀ j η * partialDeriv2 coneMap coneBasePt j ε η)
      simp_rw [hdC_v0]
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_mul, add_zero, hdC_phi]
      have hcancel : jetAreaElement z₀ * ((3 / 4) / jetAreaElement z₀) = 3 / 4 := by
        field_simp [hC_pos.ne']
      rw [hcancel]
      positivity
    linarith
  exact ⟨coneMap, coneBasePt, v₀, contDiff_coneMap, himm, hE_pos, hmin, hpde0, hlit_ne⟩

end Counterexample

end Papers.arxiv_2102_05834
