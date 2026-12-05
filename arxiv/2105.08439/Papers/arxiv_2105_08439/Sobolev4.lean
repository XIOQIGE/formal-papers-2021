module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# One-Dimensional `W^{4,2}(a, b)` Weak Derivatives and Lifting

This module formalizes scalar evaluation of iterated gradients and the `W^{4,2}(a, b)` weak
second, third, and fourth derivatives, together with two-step lifting from `W^{2,2}(a, b)`
(`arXiv:2105.08439`).

## Main declarations

* `Papers.arxiv_2105_08439.subInterval`, `Papers.arxiv_2105_08439.evalIG`: interval domain
  and directional gradient evaluation.
* `Papers.arxiv_2105_08439.wkp4Order2`, `Papers.arxiv_2105_08439.wkp4SecondDerivLp`,
  `Papers.arxiv_2105_08439.wkp4ThirdDerivLp`, `Papers.arxiv_2105_08439.wkp4FourthDeriv`,
  `Papers.arxiv_2105_08439.wkp4SecondDerivW1p`,
  `Papers.arxiv_2105_08439.wkp4ThirdDerivW1p`: scalar weak derivatives on `W^{4,2}(a, b)`.
* `Papers.arxiv_2105_08439.wkp4_of_secondDeriv_mem_wkp2`: two-step lifting from `(u, m) ∈
  W^{2,2}(a, b)²` with `u'' = m` to `u ∈ W^{4,2}(a, b)`.

## Source correspondence

* `Asymptotic.tex`:
  * Section 3 (`lines 180–186`): `wkp4SecondDerivW1p`, `wkp4ThirdDerivW1p`, `wkp4FourthDeriv`,
    `wkp4_of_secondDeriv_mem_wkp2`.

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 1: One-dimensional `W^{4,2}` derivatives and lifting helpers -/

section Wkp4Calculus

/-- Open interval `(a, b)` as an `Opens ℝ`. -/
abbrev subInterval (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

/-- Continuous linear evaluation `IteratedGradient ℝ j →L[ℝ] ℝ` at repeated unit direction `1`. -/
def evalIG : (j : ℕ) → IteratedGradient ℝ j →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | j + 1 => (evalIG j).comp (ContinuousLinearMap.apply ℝ (IteratedGradient ℝ j) (1 : ℝ))

/-- Evaluation of `evalIG 0` on `ℝ`. -/
theorem evalIG_zero_apply (x : ℝ) : evalIG 0 x = x := (rfl)

/-- Evaluation of `evalIG (j + 1)` on a `(j + 1)`-form via evaluation at `1 : ℝ`. -/
theorem evalIG_succ_apply {j : ℕ} (D : IteratedGradient ℝ (j + 1)) :
    evalIG (j + 1) D = evalIG j (D 1) := (rfl)

/-- Evaluation of `evalIG 1` on a 1-form at `1 : ℝ`. -/
theorem evalIG_one_apply (A : IteratedGradient ℝ 1) : evalIG 1 A = A 1 := (rfl)

private lemma evalIG_succ_apply_dir {j : ℕ} (D : IteratedGradient ℝ (j + 1)) (v : ℝ) :
    evalIG j (D v) = innerSL ℝ (evalIG (j + 1) D) v := by
  have hv : D v = v • D 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul D v (1 : ℝ)
  rw [hv, map_smul, smul_eq_mul, evalIG, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

/-- Projection of `u ∈ W^{4,2}(a, b)` to its underlying `W^{2,2}(a, b)` class. -/
def wkp4Order2 (a b : ℝ) (u : Wkp volume (subInterval a b) 2 4) :
    Wkp volume (subInterval a b) 2 2 :=
  Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u)

/-- Definitional unfolding of `wkp4Order2`. -/
theorem wkp4Order2_def (a b : ℝ) (u : Wkp volume (subInterval a b) 2 4) :
    wkp4Order2 a b u = Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u) := (rfl)

theorem wkp4Order2_add {a b : ℝ} (u v : Wkp volume (subInterval a b) 2 4) :
    wkp4Order2 a b (u + v) = wkp4Order2 a b u + wkp4Order2 a b v := by
  rw [wkp4Order2, wkp4Order2, wkp4Order2, ← Wkp.lowerOrderL_apply 3 u,
    ← Wkp.lowerOrderL_apply 3 v, ← Wkp.lowerOrderL_apply 3 (u + v), map_add,
    ← Wkp.lowerOrderL_apply 2, ← Wkp.lowerOrderL_apply 2, ← Wkp.lowerOrderL_apply 2, map_add]

theorem wkp4Order2_smul {a b : ℝ} (c : ℝ) (u : Wkp volume (subInterval a b) 2 4) :
    wkp4Order2 a b (c • u) = c • wkp4Order2 a b u := by
  rw [wkp4Order2, wkp4Order2, ← Wkp.lowerOrderL_apply 3 u, ← Wkp.lowerOrderL_apply 3 (c • u),
    map_smul, ← Wkp.lowerOrderL_apply 2, ← Wkp.lowerOrderL_apply 2, map_smul]

/-- Weak second derivative `u'' ∈ L²(a, b)` of `u ∈ W^{4,2}(a, b)`. -/
def wkp4SecondDerivLp {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (evalIG 1).compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 1 (wkp4Order2 a b u))

/-- Weak third derivative `u''' ∈ L²(a, b)` of `u ∈ W^{4,2}(a, b)`. -/
def wkp4ThirdDerivLp {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (evalIG 2).compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u))

/-- Weak fourth derivative `u'''' ∈ L²(a, b)` of `u ∈ W^{4,2}(a, b)`. -/
def wkp4FourthDeriv {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (evalIG 3).compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 3 u)

theorem wkp4SecondDerivLp_def {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    wkp4SecondDerivLp u =
      (evalIG 1).compLpL 2 (volume.restrict (Ioo a b))
        (Wkp.iteratedGradient 1 (wkp4Order2 a b u)) :=
  (rfl)

theorem wkp4ThirdDerivLp_def {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    wkp4ThirdDerivLp u =
      (evalIG 2).compLpL 2 (volume.restrict (Ioo a b))
        (Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u)) :=
  (rfl)

theorem wkp4FourthDeriv_def {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    wkp4FourthDeriv u =
      (evalIG 3).compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 3 u) :=
  (rfl)

theorem wkp4SecondDerivLp_ae {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    (wkp4SecondDerivLp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 1 (wkp4Order2 a b u) x 1 :=
  (evalIG 1).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 1 (wkp4Order2 a b u))

theorem wkp4ThirdDerivLp_ae {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    (wkp4ThirdDerivLp u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u) x 1 1 :=
  (evalIG 2).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u))

theorem wkp4FourthDeriv_ae {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    (wkp4FourthDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.iteratedGradient 3 u x 1 1 1 :=
  (evalIG 3).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 3 u)

private lemma wkp4SecondDerivLp_add {a b : ℝ} (u v : Wkp volume (subInterval a b) 2 4) :
    wkp4SecondDerivLp (u + v) = wkp4SecondDerivLp u + wkp4SecondDerivLp v := by
  rw [wkp4SecondDerivLp, wkp4SecondDerivLp, wkp4SecondDerivLp, wkp4Order2_add,
    ← Wkp.iteratedGradientL_apply 1, ← Wkp.iteratedGradientL_apply 1,
    ← Wkp.iteratedGradientL_apply 1, map_add, map_add]

private lemma wkp4SecondDerivLp_smul {a b : ℝ} (c : ℝ)
    (u : Wkp volume (subInterval a b) 2 4) :
    wkp4SecondDerivLp (c • u) = c • wkp4SecondDerivLp u := by
  rw [wkp4SecondDerivLp, wkp4SecondDerivLp, wkp4Order2_smul,
    ← Wkp.iteratedGradientL_apply 1, ← Wkp.iteratedGradientL_apply 1, map_smul, map_smul]

private lemma wkp4ThirdDerivLp_add {a b : ℝ} (u v : Wkp volume (subInterval a b) 2 4) :
    wkp4ThirdDerivLp (u + v) = wkp4ThirdDerivLp u + wkp4ThirdDerivLp v := by
  rw [wkp4ThirdDerivLp, wkp4ThirdDerivLp, wkp4ThirdDerivLp, ← Wkp.lowerOrderL_apply 3 u,
    ← Wkp.lowerOrderL_apply 3 v, ← Wkp.lowerOrderL_apply 3 (u + v), map_add,
    ← Wkp.iteratedGradientL_apply 2, ← Wkp.iteratedGradientL_apply 2,
    ← Wkp.iteratedGradientL_apply 2, map_add, map_add]

private lemma wkp4ThirdDerivLp_smul {a b : ℝ} (c : ℝ)
    (u : Wkp volume (subInterval a b) 2 4) :
    wkp4ThirdDerivLp (c • u) = c • wkp4ThirdDerivLp u := by
  rw [wkp4ThirdDerivLp, wkp4ThirdDerivLp, ← Wkp.lowerOrderL_apply 3 u,
    ← Wkp.lowerOrderL_apply 3 (c • u), map_smul, ← Wkp.iteratedGradientL_apply 2,
    ← Wkp.iteratedGradientL_apply 2, map_smul, map_smul]

theorem wkp4FourthDeriv_add {a b : ℝ} (u v : Wkp volume (subInterval a b) 2 4) :
    wkp4FourthDeriv (u + v) = wkp4FourthDeriv u + wkp4FourthDeriv v := by
  rw [wkp4FourthDeriv, wkp4FourthDeriv, wkp4FourthDeriv, ← Wkp.iteratedGradientL_apply 3 u,
    ← Wkp.iteratedGradientL_apply 3 v, ← Wkp.iteratedGradientL_apply 3 (u + v), map_add, map_add]

theorem wkp4FourthDeriv_smul {a b : ℝ} (c : ℝ) (u : Wkp volume (subInterval a b) 2 4) :
    wkp4FourthDeriv (c • u) = c • wkp4FourthDeriv u := by
  rw [wkp4FourthDeriv, wkp4FourthDeriv, ← Wkp.iteratedGradientL_apply 3 u,
    ← Wkp.iteratedGradientL_apply 3 (c • u), map_smul, map_smul]

private lemma wkp4SecondDeriv_hasWeakFDerivOn {a b : ℝ}
    (u : Wkp volume (subInterval a b) 2 4) :
    HasWeakFDerivOn volume (subInterval a b) (wkp4SecondDerivLp u)
      (fun x ↦ innerSL ℝ (wkp4ThirdDerivLp u x)) := by
  have hH := Wkp.hasWeakFDerivOn_iteratedGradient 1 (Wkp.lowerOrder 3 u)
  change HasWeakFDerivOn volume (subInterval a b)
    (Wkp.iteratedGradient 1 (wkp4Order2 a b u))
    (Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u)) at hH
  refine ((hH.clm_comp (evalIG 1)).congr_ae (wkp4SecondDerivLp_ae u).symm).congr_ae_deriv ?_
  filter_upwards [(evalIG 2).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u))] with x hx
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  change evalIG 1 (Wkp.iteratedGradient 2 (Wkp.lowerOrder 3 u) x v) = _
  rw [evalIG_succ_apply_dir (j := 1)]
  exact congrArg (fun r ↦ innerSL ℝ r v) hx.symm

private lemma wkp4ThirdDeriv_hasWeakFDerivOn {a b : ℝ}
    (u : Wkp volume (subInterval a b) 2 4) :
    HasWeakFDerivOn volume (subInterval a b) (wkp4ThirdDerivLp u)
      (fun x ↦ innerSL ℝ (wkp4FourthDeriv u x)) := by
  have hH := Wkp.hasWeakFDerivOn_iteratedGradient 2 u
  refine ((hH.clm_comp (evalIG 2)).congr_ae (wkp4ThirdDerivLp_ae u).symm).congr_ae_deriv ?_
  filter_upwards [(evalIG 3).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 3 u)] with x hx
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  change evalIG 2 (Wkp.iteratedGradient 3 u x v) = _
  rw [evalIG_succ_apply_dir (j := 2)]
  exact congrArg (fun r ↦ innerSL ℝ r v) hx.symm

/-- Weak second derivative `u''` of `u ∈ W^{4,2}(a, b)` as an element of `W^{1,2}(a, b)`. -/
def wkp4SecondDerivW1p {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    W1p volume (subInterval a b) 2 :=
  W1p.mk (wkp4SecondDerivLp u) (wkp4ThirdDerivLp u) (wkp4SecondDeriv_hasWeakFDerivOn u)

/-- Weak third derivative `u'''` of `u ∈ W^{4,2}(a, b)` as an element of `W^{1,2}(a, b)`. -/
def wkp4ThirdDerivW1p {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    W1p volume (subInterval a b) 2 :=
  W1p.mk (wkp4ThirdDerivLp u) (wkp4FourthDeriv u) (wkp4ThirdDeriv_hasWeakFDerivOn u)

@[simp]
theorem wkp4SecondDerivW1p_value {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    W1p.value (wkp4SecondDerivW1p u) = wkp4SecondDerivLp u := W1p.value_mk _ _ _

@[simp]
theorem wkp4SecondDerivW1p_gradient {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    W1p.gradient (wkp4SecondDerivW1p u) = wkp4ThirdDerivLp u := W1p.gradient_mk _ _ _

@[simp]
theorem wkp4ThirdDerivW1p_value {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    W1p.value (wkp4ThirdDerivW1p u) = wkp4ThirdDerivLp u := W1p.value_mk _ _ _

@[simp]
theorem wkp4ThirdDerivW1p_gradient {a b : ℝ} (u : Wkp volume (subInterval a b) 2 4) :
    W1p.gradient (wkp4ThirdDerivW1p u) = wkp4FourthDeriv u := W1p.gradient_mk _ _ _

theorem wkp4SecondDerivW1p_zero (a b : ℝ) :
    wkp4SecondDerivW1p (0 : Wkp volume (subInterval a b) 2 4) = 0 := by
  apply W1p.ext_value
  rw [wkp4SecondDerivW1p_value, ← W1p.valueL_apply, map_zero, wkp4SecondDerivLp, wkp4Order2,
    ← Wkp.lowerOrderL_apply, ← Wkp.lowerOrderL_apply, ← Wkp.iteratedGradientL_apply, map_zero,
    map_zero, map_zero, map_zero]

theorem wkp4SecondDerivW1p_add {a b : ℝ} (u v : Wkp volume (subInterval a b) 2 4) :
    wkp4SecondDerivW1p (u + v) = wkp4SecondDerivW1p u + wkp4SecondDerivW1p v := by
  apply W1p.ext_value
  rw [wkp4SecondDerivW1p_value, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
    wkp4SecondDerivW1p_value, wkp4SecondDerivW1p_value, wkp4SecondDerivLp_add]

theorem wkp4SecondDerivW1p_smul {a b : ℝ} (c : ℝ) (u : Wkp volume (subInterval a b) 2 4) :
    wkp4SecondDerivW1p (c • u) = c • wkp4SecondDerivW1p u := by
  apply W1p.ext_value
  rw [wkp4SecondDerivW1p_value, ← W1p.valueL_apply, map_smul, W1p.valueL_apply,
    wkp4SecondDerivW1p_value, wkp4SecondDerivLp_smul]

theorem wkp4ThirdDerivW1p_zero (a b : ℝ) :
    wkp4ThirdDerivW1p (0 : Wkp volume (subInterval a b) 2 4) = 0 := by
  apply W1p.ext_value
  rw [wkp4ThirdDerivW1p_value, ← W1p.valueL_apply, map_zero, wkp4ThirdDerivLp,
    ← Wkp.lowerOrderL_apply, ← Wkp.iteratedGradientL_apply, map_zero, map_zero, map_zero]

theorem wkp4ThirdDerivW1p_add {a b : ℝ} (u v : Wkp volume (subInterval a b) 2 4) :
    wkp4ThirdDerivW1p (u + v) = wkp4ThirdDerivW1p u + wkp4ThirdDerivW1p v := by
  apply W1p.ext_value
  rw [wkp4ThirdDerivW1p_value, ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
    wkp4ThirdDerivW1p_value, wkp4ThirdDerivW1p_value, wkp4ThirdDerivLp_add]

theorem wkp4ThirdDerivW1p_smul {a b : ℝ} (c : ℝ) (u : Wkp volume (subInterval a b) 2 4) :
    wkp4ThirdDerivW1p (c • u) = c • wkp4ThirdDerivW1p u := by
  apply W1p.ext_value
  rw [wkp4ThirdDerivW1p_value, ← W1p.valueL_apply, map_smul, W1p.valueL_apply,
    wkp4ThirdDerivW1p_value, wkp4ThirdDerivLp_smul]

/-- Lifting `(u₂ ∈ W^{2,2}(a, b), m₂ ∈ W^{2,2}(a, b))` with `u₂'' = m₂` into `W^{4,2}(a, b)`. -/
theorem wkp4_of_secondDeriv_mem_wkp2 {a b : ℝ} (u2 m2 : Wkp volume (subInterval a b) 2 2)
    (hm : (fun x ↦ Wkp.iteratedGradient 1 u2 x 1) =ᵐ[volume.restrict (Ioo a b)]
      Wkp.value 2 m2) :
    ∃ u4 : Wkp volume (subInterval a b) 2 4,
      Wkp.value 4 u4 = Wkp.value 2 u2 ∧
      wkp4SecondDerivW1p u4 = Wkp.lowerOrder 1 m2 ∧
      wkp4ThirdDerivW1p u4 = Wkp.derivW1pL a b 2 m2 ∧
      wkp4FourthDeriv u4 =
        (evalIG 1).compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 1 m2) := by
  let u1 : W1p volume (subInterval a b) 2 := Wkp.derivW1pL a b 2 u2
  have hu1_val : W1p.value u1 = W1p.gradient (Wkp.lowerOrder 1 u2) := Wkp.value_derivW1pL u2
  have hu1_weak : HasWeakLineDerivOn volume (subInterval a b) (W1p.value u1)
      (Wkp.value 2 m2) 1 := by
    rw [hu1_val]; exact (Wkp.hasWeakLineDerivOn_gradient_lowerOrder u2).congr_ae_deriv hm
  obtain ⟨u3, hu3⟩ := (Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn 2
    (W1p.value u1)).2 fun v ↦ ⟨v • m2, by
      have hsm := (hu1_weak.smul_direction v).congr_ae_deriv (Lp.coeFn_smul v (Wkp.value 2 m2)).symm
      rw [← Wkp.valueL_apply 2 m2, ← map_smul, Wkp.valueL_apply] at hsm
      simpa only [smul_eq_mul, mul_one] using hsm⟩
  have hu2_weak : HasWeakLineDerivOn volume (subInterval a b) (Wkp.value 2 u2)
      (Wkp.value 3 u3) 1 := by
    rw [hu3, hu1_val, ← Wkp.value_lowerOrder_one u2]
    refine ((W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u2)).hasWeakLineDerivOn 1).congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul]
  obtain ⟨u4, hu4⟩ := (Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn 3
    (Wkp.value 2 u2)).2 fun v ↦ ⟨v • u3, by
      have hsm := (hu2_weak.smul_direction v).congr_ae_deriv (Lp.coeFn_smul v (Wkp.value 3 u3)).symm
      rw [← Wkp.valueL_apply 3 u3, ← map_smul, Wkp.valueL_apply] at hsm
      simpa only [smul_eq_mul, mul_one] using hsm⟩
  have hord2 : wkp4Order2 a b u4 = u2 := by
    apply Wkp.ext 2; rw [wkp4Order2, ← Wkp.value_succ 2, ← Wkp.value_succ 3, hu4]
  have h2nd : wkp4SecondDerivLp u4 = Wkp.value 2 m2 := by
    apply Lp.ext; filter_upwards [wkp4SecondDerivLp_ae u4, hm] with x hx1 hx2; rw [hx1, hord2, hx2]
  have hw1 : wkp4SecondDerivW1p u4 = Wkp.lowerOrder 1 m2 := by
    apply W1p.ext_value; rw [wkp4SecondDerivW1p_value, h2nd, Wkp.value_lowerOrder_one]
  have h3rd : wkp4ThirdDerivLp u4 = W1p.value (Wkp.derivW1pL a b 2 m2) := by
    rw [← wkp4SecondDerivW1p_gradient, hw1, Wkp.value_derivW1pL]
  have hw2 : wkp4ThirdDerivW1p u4 = Wkp.derivW1pL a b 2 m2 := by
    apply W1p.ext_value; rw [wkp4ThirdDerivW1p_value, h3rd]
  have h4th : wkp4FourthDeriv u4 =
      (evalIG 1).compLpL 2 (volume.restrict (Ioo a b)) (Wkp.iteratedGradient 1 m2) := by
    rw [← wkp4ThirdDerivW1p_gradient, hw2]
    apply Lp.ext
    filter_upwards [Wkp.gradient_derivW1pL_ae m2,
      (evalIG 1).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
        (Wkp.iteratedGradient 1 m2)] with x hx1 hx2
    rw [hx1, hx2, evalIG_one_apply]
  exact ⟨u4, hu4, hw1, hw2, h4th⟩

end Wkp4Calculus

end

end Papers.arxiv_2105_08439

end
