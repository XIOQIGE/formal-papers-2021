module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.EulerLagrange
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Face Geometry, Smooth Cutoffs, Null Hyperplanes, and Nonlocal Partial Derivative Continuity

Geometric and analytic infrastructure supporting the natural traction boundary conditions
(`Eq. (30)`) and piecewise right-differentiable integration by parts
(`BoundaryConditions`):

- Coordinate projection `removeCoord` onto `Fin m` faces and smooth boundary cutoff `faceCutoff`
  supported in a collar near a single face `x j = a j` or `x j = b j`.
- Null measure of coordinate hyperplanes (`volume_hyperplane_eq_zero`) and equality of closed-box
  and open-box integrals (`setIntegral_boxDomain_eq_openBoxDomain`).
- Continuity of `nonlocalPartDeriv` for `C¹` displacements and parametric continuity of compact-box
  set integrals (`continuous_nonlocalPartDeriv`, `continuousOn_setIntegral_of_isCompact_box`).

## Main declarations

- `removeCoord`, `contDiff_removeCoord`, `removeCoord_notMem_openFaceBoxDomain_of_ne`.
- `faceCutoff`, `contDiff_faceCutoff`, `faceCutoff_eq_target`, `faceCutoff_eq_opposite`,
  `deriv_faceCutoff_eq_zero_of_notMem_Ioo`.
- `volume_hyperplane_eq_zero`, `setIntegral_boxDomain_eq_openBoxDomain`.
- `continuous_nonlocalPartDeriv`, `continuousOn_setIntegral_of_isCompact_box`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: GDE}`
  (`Main.tex:347–380`, Eqs. (27)–(33)) and `\label{sec: Appendix_B}` (`Main.tex:657–710`,
  Eqs. (48)–(54)).
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Coordinate Removal, Smooth Face Cutoffs, and Null Hyperplanes -/

section FaceGeometryAndCutoffs

/-- Drop coordinate `j` from `x : EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def removeCoord {m : ℕ} (j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Fin.removeNth j (WithLp.ofLp x))
theorem removeCoord_def {m : ℕ} (j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    removeCoord j x = WithLp.toLp 2 (Fin.removeNth j (WithLp.ofLp x)) := by rfl

@[simp] theorem removeCoord_apply {m : ℕ} (j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) :
    removeCoord j x r = x (j.succAbove r) := by
  simp [removeCoord_def, Fin.removeNth]

@[simp] theorem removeCoord_insertCoord {m : ℕ} (j : Fin (m + 1))
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    removeCoord j (insertCoord j u s) = u := by
  ext r
  simp [removeCoord_apply, insertCoord_apply_succAbove]

@[simp] theorem removeCoord_faceParam {m : ℕ} (a b : Fin (m + 1) → ℝ) (j : Fin (m + 1))
    (upper : Bool) (u : EuclideanSpace ℝ (Fin m)) :
    removeCoord j (faceParam a b j upper u) = u := by
  rw [faceParam_def, removeCoord_insertCoord]

@[simp] theorem removeCoord_updateCoord_same {m : ℕ} (j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ) :
    removeCoord j (updateCoord x j s) = removeCoord j x := by
  ext r
  simp [removeCoord_apply]

private noncomputable def removeCoordCLM {m : ℕ} (j : Fin (m + 1)) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun r : Fin m ↦
      (ContinuousLinearMap.proj (j.succAbove r)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).toContinuousLinearMap)

private lemma removeCoordCLM_apply {m : ℕ} (j : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) : removeCoordCLM j x = removeCoord j x := by
  ext r
  simp [removeCoordCLM, removeCoord_apply]

theorem contDiff_removeCoord {m : ℕ} (j : Fin (m + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (removeCoord j : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin m)) := by
  rw [show (removeCoord j : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m)) =
      removeCoordCLM j from funext (removeCoordCLM_apply j)]
  exact (removeCoordCLM j).contDiff

theorem removeCoord_notMem_openFaceBoxDomain_of_ne {m : ℕ} (a b : Fin (m + 1) → ℝ)
    {j₀ k : Fin (m + 1)} (hkj : k ≠ j₀) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x k ∉ Set.Ioo (a k) (b k)) :
    removeCoord j₀ x ∉ openFaceBoxDomain a b j₀ := by
  intro hmem
  rw [openFaceBoxDomain_def] at hmem
  rcases Fin.exists_succAbove_eq hkj with ⟨r, hr⟩
  have hr_mem := hmem r
  rw [removeCoord_apply, hr] at hr_mem
  exact hx hr_mem

/-- Smooth 1D cutoff supported near the upper (`upper = true`, value `1` on `[b₀ - (b₀-a₀)/4, ∞)`
and `0` on `(-∞, a₀ + (b₀-a₀)/4]`) or lower (`upper = false`, `1 - f`) boundary of `[a₀, b₀]`. -/
noncomputable def faceCutoff (a₀ b₀ : ℝ) (upper : Bool) (s : ℝ) : ℝ :=
  let f := Real.smoothTransition (2 * (s - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀))
  if upper then f else 1 - f
theorem faceCutoff_def (a₀ b₀ : ℝ) (upper : Bool) (s : ℝ) :
    faceCutoff a₀ b₀ upper s =
      let f := Real.smoothTransition (2 * (s - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀))
      if upper then f else 1 - f := by rfl

theorem contDiff_faceCutoff (a₀ b₀ : ℝ) (upper : Bool) :
    ContDiff ℝ (⊤ : ℕ∞) (faceCutoff a₀ b₀ upper) := by
  have harg : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ ↦ 2 * (s - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀)) :=
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const (b₀ - a₀))
  have hf : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ ↦ Real.smoothTransition (2 * (s - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀))) :=
    Real.smoothTransition.contDiff.comp harg
  rw [show faceCutoff a₀ b₀ upper =
      if upper then
        fun s : ℝ ↦ Real.smoothTransition (2 * (s - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀))
      else
        fun s : ℝ ↦ 1 - Real.smoothTransition (2 * (s - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀)) from
    funext fun s ↦ by cases upper <;> simp [faceCutoff_def]]
  cases upper
  · exact contDiff_const.sub hf
  · exact hf

theorem faceCutoff_eq_target {a₀ b₀ : ℝ} (hab : a₀ < b₀) (upper : Bool) :
    faceCutoff a₀ b₀ upper (if upper then b₀ else a₀) = 1 := by
  have hpos : 0 < b₀ - a₀ := sub_pos.mpr hab
  cases upper
  · have hle : 2 * (a₀ - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀) ≤ 0 := by
      have hnum : 2 * (a₀ - (a₀ + (b₀ - a₀) / 4)) ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum hpos.le
    simp only [faceCutoff_def, Bool.false_eq_true, ↓reduceIte,
      Real.smoothTransition.zero_of_nonpos hle, sub_zero]
  · have hge : 1 ≤ 2 * (b₀ - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀) := by
      rw [le_div_iff₀ hpos]
      linarith
    simp only [faceCutoff_def, ↓reduceIte, Real.smoothTransition.one_of_one_le hge]

theorem faceCutoff_eq_opposite {a₀ b₀ : ℝ} (hab : a₀ < b₀) (upper : Bool) :
    faceCutoff a₀ b₀ upper (if upper then a₀ else b₀) = 0 := by
  have hpos : 0 < b₀ - a₀ := sub_pos.mpr hab
  cases upper
  · have hge : 1 ≤ 2 * (b₀ - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀) := by
      rw [le_div_iff₀ hpos]
      linarith
    simp only [faceCutoff_def, Bool.false_eq_true, ↓reduceIte,
      Real.smoothTransition.one_of_one_le hge, sub_self]
  · have hle : 2 * (a₀ - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀) ≤ 0 := by
      have hnum : 2 * (a₀ - (a₀ + (b₀ - a₀) / 4)) ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum hpos.le
    simp only [faceCutoff_def, ↓reduceIte, Real.smoothTransition.zero_of_nonpos hle]

theorem deriv_faceCutoff_eq_zero_of_notMem_Ioo {a₀ b₀ : ℝ} (hab : a₀ < b₀) (upper : Bool)
    {s : ℝ} (hs : s ∉ Set.Ioo a₀ b₀) : deriv (faceCutoff a₀ b₀ upper) s = 0 := by
  have hpos : 0 < b₀ - a₀ := sub_pos.mpr hab
  have hcases : s < a₀ + (b₀ - a₀) / 4 ∨ b₀ - (b₀ - a₀) / 4 < s := by
    rcases not_and_or.mp hs with hle | hge
    · exact Or.inl (by linarith [not_lt.mp hle])
    · exact Or.inr (by linarith [not_lt.mp hge])
  rcases hcases with hlt | hgt
  · have hnhds : Set.Iio (a₀ + (b₀ - a₀) / 4) ∈ nhds s := isOpen_Iio.mem_nhds hlt
    have hev : faceCutoff a₀ b₀ upper =ᶠ[nhds s] fun _ ↦ if upper then 0 else 1 := by
      refine Filter.mem_of_superset hnhds fun t (ht : t < a₀ + (b₀ - a₀) / 4) ↦ ?_
      have hle : 2 * (t - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
      change faceCutoff a₀ b₀ upper t = if upper then 0 else 1
      rw [faceCutoff_def, Real.smoothTransition.zero_of_nonpos hle]
      cases upper <;> simp
    exact ((hasDerivAt_const s _).congr_of_eventuallyEq hev).deriv
  · have hnhds : Set.Ioi (b₀ - (b₀ - a₀) / 4) ∈ nhds s := isOpen_Ioi.mem_nhds hgt
    have hev : faceCutoff a₀ b₀ upper =ᶠ[nhds s] fun _ ↦ if upper then 1 else 0 := by
      refine Filter.mem_of_superset hnhds fun t (ht : b₀ - (b₀ - a₀) / 4 < t) ↦ ?_
      have hge : 1 ≤ 2 * (t - (a₀ + (b₀ - a₀) / 4)) / (b₀ - a₀) := by
        rw [le_div_iff₀ hpos]; linarith
      change faceCutoff a₀ b₀ upper t = if upper then 1 else 0
      rw [faceCutoff_def, Real.smoothTransition.one_of_one_le hge]
      cases upper <;> simp
    exact ((hasDerivAt_const s _).congr_of_eventuallyEq hev).deriv

/-- Every coordinate hyperplane `{x | x k = c}` in `EuclideanSpace ℝ (Fin d)` has volume `0`. -/
theorem volume_hyperplane_eq_zero {d : ℕ} (k : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x k = c} = 0 := by
  let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {x : EuclideanSpace ℝ (Fin d) | x k = c}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [vsub_eq_sub, vadd_eq_add, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]
        ring }
  have hAne : A ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single k (c + 1) ∈ (A : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [htop]; trivial
    have hval : (EuclideanSpace.single k (c + 1) : EuclideanSpace ℝ (Fin d)) k = c := hmem
    simp at hval
  exact Measure.addHaar_affineSubspace volume A hAne

/-- Closed rectangular box sets and open rectangular box sets are equal a.e. (`volume (∂Ω) = 0`). -/
theorem boxDomain_ae_eq_openBoxDomain {d : ℕ} (a b : Fin d → ℝ) :
    (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] openBoxDomain a b := by
  have hsub : openBoxDomain a b ⊆ boxDomain a b := fun x hx ↦ by
    rw [openBoxDomain_def] at hx
    rw [boxDomain_def]
    exact fun k ↦ Set.Ioo_subset_Icc_self (hx k)
  have hdiff_sub : boxDomain a b \ openBoxDomain a b ⊆
      ⋃ k : Fin d, ({x : EuclideanSpace ℝ (Fin d) | x k = a k} ∪
        {x : EuclideanSpace ℝ (Fin d) | x k = b k}) := by
    intro x ⟨hxBox, hxNotOpen⟩
    rw [boxDomain_def] at hxBox
    rw [openBoxDomain_def, Set.mem_ofPred_eq, not_forall] at hxNotOpen
    rcases hxNotOpen with ⟨k, hkNot⟩
    rw [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    have hkBox := hxBox k
    rcases eq_or_lt_of_le hkBox.1 with ha | hlt1
    · exact Or.inl ha.symm
    · rcases eq_or_lt_of_le hkBox.2 with hb | hlt2
      · exact Or.inr hb
      · exact absurd ⟨hlt1, hlt2⟩ hkNot
  have hdiff_null : volume (boxDomain a b \ openBoxDomain a b) = 0 := by
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun k ↦ ?_)
    exact measure_union_null (volume_hyperplane_eq_zero k (a k)) (volume_hyperplane_eq_zero k (b k))
  rw [ae_eq_set]
  refine ⟨hdiff_null, ?_⟩
  rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

/-- Closed rectangular box integrals equal open rectangular box integrals (`volume (∂Ω) = 0`),
without integrability hypotheses on `f`. -/
theorem setIntegral_boxDomain_eq_openBoxDomain {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a b : Fin d → ℝ) (f : EuclideanSpace ℝ (Fin d) → E) :
    (∫ x in boxDomain a b, f x) = ∫ x in openBoxDomain a b, f x :=
  MeasureTheory.setIntegral_congr_set (boxDomain_ae_eq_openBoxDomain a b)

/-- Continuity of `nonlocalPartDeriv` for constant horizons and a `C¹` scalar field. -/
theorem continuous_nonlocalPartDeriv {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {ℓMinus ℓPlus : ℝ} {cMinus cPlus : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Continuous (Function.uncurry K))
    (hcM : Continuous cMinus) (hcP : Continuous cPlus)
    (j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (nonlocalPartDeriv K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus) cMinus cPlus j φ) := by
  have hcoord : Continuous (coordDeriv j φ) := by
    rw [show coordDeriv j φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j (1 : ℝ)) from
      funext fun y ↦ coordDeriv_eq_fderiv j ((hφ.differentiable one_ne_zero) y)]
    exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦
    K p.1 (p.1 + p.2 • EuclideanSpace.single j (1 : ℝ)) *
      coordDeriv j φ (p.1 + p.2 • EuclideanSpace.single j (1 : ℝ))
  have hG : Continuous G := by
    have hshift : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        p.1 + p.2 • EuclideanSpace.single j (1 : ℝ)) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    exact (hK.comp (continuous_fst.prodMk hshift)).mul (hcoord.comp hshift)
  have hupd : ∀ (x : EuclideanSpace ℝ (Fin d)) (u : ℝ),
      updateCoord x j (u + x j) = x + u • EuclideanSpace.single j (1 : ℝ) := fun x u ↦ by
    ext k
    by_cases hk : k = j
    · subst hk; simp [updateCoord_apply_same, add_comm]
    · simp [hk, PiLp.add_apply, PiLp.smul_apply]
  have hshiftM : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ s in (x j - ℓMinus)..(x j),
          K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) =
        ∫ u in (-ℓMinus)..(0 : ℝ), G (x, u) := fun x ↦ by
    have hs := (intervalIntegral.integral_comp_add_right
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) (x j)
      (a := -ℓMinus) (b := 0)).symm
    simp only [neg_add_eq_sub, zero_add] at hs
    rw [hs]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [G, hupd x u]
  have hshiftP : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ s in (x j)..(x j + ℓPlus),
          K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) =
        ∫ u in (0 : ℝ)..ℓPlus, G (x, u) := fun x ↦ by
    have hs := (intervalIntegral.integral_comp_add_right
      (fun s ↦ K x (updateCoord x j s) * coordDeriv j φ (updateCoord x j s)) (x j)
      (a := 0) (b := ℓPlus)).symm
    simp only [zero_add, add_comm ℓPlus (x j)] at hs
    rw [hs]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [G, hupd x u]
  have hfun : nonlocalPartDeriv K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus) cMinus cPlus j φ =
      fun x ↦ cMinus x * (∫ u in (-ℓMinus)..(0 : ℝ), G (x, u)) +
        cPlus x * (∫ u in (0 : ℝ)..ℓPlus, G (x, u)) := funext fun x ↦ by
    rw [nonlocalPartDeriv_def, hshiftM x, hshiftP x]
  rw [hfun]
  have hcIntM : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ u in (-ℓMinus)..(0 : ℝ), G (x, u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x u ↦ G (x, u)) hG (-ℓMinus) 0
  have hcIntP : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ u in (0 : ℝ)..ℓPlus, G (x, u)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x u ↦ G (x, u)) hG 0 ℓPlus
  exact (hcM.mul hcIntM).add (hcP.mul hcIntP)

/-- Parametric continuity of compact-domain set integrals for any finite-dimensional inner
product domain `E`. -/
theorem continuousOn_setIntegral_of_isCompact_box {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsCompact K) {t1 t2 : ℝ} (ht12 : t1 ≤ t2)
    {f : ℝ → E → ℝ} (ht : ContinuousOn (fun p : ℝ × E ↦ f p.1 p.2) (Set.Icc t1 t2 ×ˢ K)) :
    ContinuousOn (fun t ↦ ∫ x in K, f t x) (Set.Icc t1 t2) := by
  by_cases hKne : K.Nonempty
  · have hprod_ne : (Set.Icc t1 t2 ×ˢ K).Nonempty :=
      ⟨(t1, hKne.some), Set.left_mem_Icc.mpr ht12, hKne.some_mem⟩
    rcases (isCompact_Icc.prod hK).exists_isMaxOn hprod_ne ht.norm with ⟨p0, _, hp0max⟩
    let M : ℝ := ‖f p0.1 p0.2‖
    intro t0 ht0
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with t htm
      have htx : ContinuousOn (fun x ↦ f t x) K :=
        ht.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ Set.mk_mem_prod htm hx
      exact htx.aestronglyMeasurable hK.measurableSet
    · filter_upwards [eventually_mem_nhdsWithin] with t htm
      refine ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_
      exact hp0max (Set.mk_mem_prod htm hx)
    · exact integrableOn_const hK.measure_ne_top
    · refine ae_restrict_of_forall_mem hK.measurableSet fun x hx ↦ ?_
      exact (ht.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t htm ↦ Set.mk_mem_prod htm hx) t0 ht0
  · have hKemp : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    simp only [hKemp, MeasureTheory.setIntegral_empty]
    exact continuousOn_const

end FaceGeometryAndCutoffs

end Papers.arxiv_2104_05818
