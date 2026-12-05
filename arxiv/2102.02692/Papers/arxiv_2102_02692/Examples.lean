module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. P. Fatelo, N. Martins-Ferreira,
   "Mobility spaces and geodesics for the n-sphere", arXiv:2102.02692v1,
   https://arxiv.org/abs/2102.02692v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2102_02692.ProductConstruction

/-!
# Algebraic, Transport, and Lozenge Examples of Mobi Spaces

This module formalizes Subsections 4.1 (`\label{ex1to4}`), 4.2 (`\label{ex5to9}`),
4.4 (`\label{ex12}`), and the algebraic/polynomial non-affineness proofs of Subsection 4.5
(`\label{affineness}`) of Fatelo and Martins-Ferreira, *Mobility spaces and geodesics for the
n-sphere* (`arXiv:2102.02692v1`). Physical examples from Subsection 4.3 are formalized in
`Papers.arxiv_2102_02692.PhysicsExamples`.

## Main declarations

- `Papers.arxiv_2102_02692.MobiSpace.equiv`, `AffineMobiSpace.equiv`: transport of mobi space
  structures along a bijection (`\label{ex4}`).
- `Papers.arxiv_2102_02692.affineMobiSpacePosRealLog`,
  `Papers.arxiv_2102_02692.affineMobiSpacePosRealInv`: Examples 4.1(2a) and 4.1(2b) on `ℝ⁺`
  (`\label{ex2}`, `\label{ex3}`).
- `Papers.arxiv_2102_02692.mobiSpaceInjective`, `mobiSpaceQuadraticExtraDim`,
  `affineMobiSpaceReciprocalExtraDim`, `mobiSpaceCubicExtraDim`: Examples 4.2(1)–(4)
  (`\label{ex6}`–`\label{ex9}`).
- `Papers.arxiv_2102_02692.not_affine_quadraticExtraDim`, `not_affine_cubicExtraDim`:
  non-affineness of the quadratic and cubic extra-dimension examples (`\label{affineness}`).
- `Papers.arxiv_2102_02692.Lozenge`, `Papers.arxiv_2102_02692.instMobiAlgebraLozenge`,
  `Papers.arxiv_2102_02692.affineMobiSpaceUnitIntervalLozenge`: the lozenge mobi algebra and
  its action on `[0, 1]` (`\label{ex12}`, `\label{ex_lozenge}`).

## Source correspondence

- Subsection 4.1 (`\label{ex1to4}`, `\label{ex1}`, `\label{ex4}`, `\label{ex2}`, `\label{ex3}`)
- Subsection 4.2 (`\label{ex5to9}`, `\label{ex6}`, `\label{ex7}`, `\label{ex8}`, `\label{ex9}`)
- Subsection 4.4 (`\label{ex12}`, `\label{ex_lozenge}`)
- Subsection 4.5 (`\label{affineness}`, quadratic and cubic cases)
-/

@[expose] public section

namespace Papers.arxiv_2102_02692

open MobiAlgebra MobiSpace
attribute [local instance] instMobiAlgebraUnitInterval instAffineMobiSpaceSelf

section Transport

variable {A : Type*} [MobiAlgebra A] {X Y : Type*}

/-- Transport of an `A`-mobi space structure along a bijection `e : X ≃ Y`
(Subsection 4.1(2), `\label{ex4}`). -/
@[instance_reducible]
def MobiSpace.equiv [MobiSpace A Y] (e : X ≃ Y) : MobiSpace A X where
  q x a y := e.symm (MobiSpace.q (A := A) (e x) a (e y))
  space_0 x y := by simp [MobiSpace.space_0]
  space_1 x y := by simp [MobiSpace.space_1]
  space_idem x a := by simp [MobiSpace.space_idem]
  space_cancel {x y₁ y₂} h := e.injective (MobiSpace.space_cancel (e.symm.injective h))
  space_homo x y a b c := by simp [MobiSpace.space_homo]

/-- Transport of an affine `A`-mobi space structure along a bijection `e : X ≃ Y`
(Subsection 4.1(2), `\label{ex4}`). -/
@[instance_reducible]
def AffineMobiSpace.equiv [AffineMobiSpace A Y] (e : X ≃ Y) : AffineMobiSpace A X :=
  let _ : MobiSpace A X := MobiSpace.equiv e
  { toMobiSpace := inferInstance
    space_affine := fun x₁ x₂ y₁ y₂ a ↦ by
      change e.symm (MobiSpace.q (A := A) (e (e.symm (MobiSpace.q (A := A) (e x₁) a (e y₁))))
        half (e (e.symm (MobiSpace.q (A := A) (e x₂) a (e y₂))))) =
        e.symm (MobiSpace.q (A := A) (e (e.symm (MobiSpace.q (A := A) (e x₁) half (e x₂))))
        a (e (e.symm (MobiSpace.q (A := A) (e y₁) half (e y₂)))))
      simp only [Equiv.apply_symm_apply, AffineMobiSpace.space_affine] }

/-- Positive real numbers `ℝ⁺ = {x : ℝ // 0 < x}`. -/
abbrev PosReal : Type := {x : ℝ // 0 < x}

/-- Equivalence `PosReal ≃ ℝ` via `Real.log` and `Real.exp`. -/
noncomputable def posRealLogEquiv : PosReal ≃ ℝ where
  toFun x := Real.log x.1
  invFun t := ⟨Real.exp t, Real.exp_pos t⟩
  left_inv x := Subtype.ext (Real.exp_log x.2)
  right_inv t := Real.log_exp t

/-- Example 4.1(2a) (`\label{ex2}`): `PosReal` is an affine `unitInterval`-mobi space with
`q(x, a, y) = x ^ (1 - a) * y ^ a`, obtained by transport along `Real.log`. -/
@[instance_reducible]
noncomputable def affineMobiSpacePosRealLog : AffineMobiSpace unitInterval PosReal :=
  AffineMobiSpace.equiv posRealLogEquiv

/-- Explicit formula `q(x, a, y) = x ^ (1 - a) * y ^ a` for Example 4.1(2a) (`\label{ex2}`). -/
theorem affineMobiSpacePosRealLog_apply (x y : PosReal) (a : unitInterval) :
    ((affineMobiSpacePosRealLog.q x a y : PosReal) : ℝ) =
      (x : ℝ) ^ (1 - (a : ℝ)) * (y : ℝ) ^ (a : ℝ) := by
  change Real.exp ((1 - (a : ℝ)) * Real.log x.1 + (a : ℝ) * Real.log y.1) =
    x.1 ^ (1 - (a : ℝ)) * y.1 ^ (a : ℝ)
  rw [Real.exp_add, mul_comm (1 - (a : ℝ)), mul_comm (a : ℝ),
    ← Real.rpow_def_of_pos x.2, ← Real.rpow_def_of_pos y.2]

/-- Inversion equivalence `PosReal ≃ PosReal` given by `x ↦ x⁻¹`. -/
noncomputable def posRealInvEquiv : PosReal ≃ PosReal where
  toFun x := ⟨x.1⁻¹, inv_pos.mpr x.2⟩
  invFun x := ⟨x.1⁻¹, inv_pos.mpr x.2⟩
  left_inv x := Subtype.ext (inv_inv x.1)
  right_inv x := Subtype.ext (inv_inv x.1)

/-- Example 4.1(2b) (`\label{ex3}`): `PosReal` is an affine `unitInterval`-mobi space with
`q(x, a, y) = (x * y) / (a * x + (1 - a) * y)`, obtained by transport along `x ↦ x⁻¹`. -/
@[instance_reducible]
noncomputable def affineMobiSpacePosRealInv : AffineMobiSpace unitInterval PosReal :=
  let _ : AffineMobiSpace unitInterval PosReal := affineMobiSpaceConvexSet (convex_Ioi (0 : ℝ))
  AffineMobiSpace.equiv posRealInvEquiv

/-- Explicit formula `q(x, a, y) = (x * y) / (a * x + (1 - a) * y)` for Example 4.1(2b)
(`\label{ex3}`). -/
theorem affineMobiSpacePosRealInv_apply (x y : PosReal) (a : unitInterval) :
    ((affineMobiSpacePosRealInv.q x a y : PosReal) : ℝ) =
      ((x : ℝ) * (y : ℝ)) / ((a : ℝ) * (x : ℝ) + (1 - (a : ℝ)) * (y : ℝ)) := by
  have hx : (x : ℝ) ≠ 0 := x.2.ne'
  have hy : (y : ℝ) ≠ 0 := y.2.ne'
  have hden : (a : ℝ) * (x : ℝ) + (1 - (a : ℝ)) * (y : ℝ) ≠ 0 := by
    have ha0 : 0 ≤ (a : ℝ) := a.2.1
    have ha1 : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.2.2
    have hpos : 0 < (a : ℝ) * (x : ℝ) + (1 - (a : ℝ)) * (y : ℝ) := by
      rcases eq_or_lt_of_le ha0 with ha0' | ha0'
      · rw [← ha0']
        linarith [y.2]
      · nlinarith [x.2, y.2]
    exact hpos.ne'
  have h1 : (1 - (a : ℝ)) * (x : ℝ)⁻¹ + (a : ℝ) * (y : ℝ)⁻¹ =
      ((a : ℝ) * (x : ℝ) + (1 - (a : ℝ)) * (y : ℝ)) / ((x : ℝ) * (y : ℝ)) := by
    field_simp [hx, hy]
    ring
  change ((1 - (a : ℝ)) * (x : ℝ)⁻¹ + (a : ℝ) * (y : ℝ)⁻¹)⁻¹ =
    ((x : ℝ) * (y : ℝ)) / ((a : ℝ) * (x : ℝ) + (1 - (a : ℝ)) * (y : ℝ))
  rw [h1, inv_div]

end Transport

section ExtraDimExamples

/-- Example 4.2(4) (`\label{ex9}`): for any convex `I : Set ℝ` and injective `f : ℝ → ℝ` on `I`,
`ℝ × I` is a `unitInterval`-mobi space via Theorem 3.2 with `g = 1` and `K = 0`. -/
@[instance_reducible]
noncomputable def mobiSpaceInjective {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : Set.InjOn f I) : MobiSpace unitInterval (ℝ × I) :=
  MobiSpace.extraDim f (fun _ ↦ 1) hI
    (fun s hs t ht hts heq ↦ hts (hf hs ht (by simpa using heq)).symm)
    ℝ (fun _ ↦ 0)

/-- Closed-form formula (Equation (25), `\label{exgeneral}`) for `mobiSpaceInjective` when
`s ≠ t`. -/
theorem mobiSpaceInjective_apply_ne {f : ℝ → ℝ} {I : Set ℝ} {hI : Convex ℝ I}
    {hf : Set.InjOn f I} (x y : ℝ) {s t : I} (hst : s ≠ t) (a : unitInterval) :
    (mobiSpaceInjective hI hf).q (x, s) a (y, t) =
      (x + (y - x) * ((f ((s : ℝ) + (a : ℝ) * ((t : ℝ) - (s : ℝ))) - f s) / (f t - f s)),
        ⟨(s : ℝ) + (a : ℝ) * ((t : ℝ) - (s : ℝ)), by
          convert hI s.2 t.2 (sub_nonneg.mpr a.2.2) a.2.1 (by ring) using 1
          dsimp [smul_eq_mul]
          ring⟩) := by
  let instI : MobiSpace unitInterval I := (affineMobiSpaceConvexSet hI).toMobiSpace
  have hft : f t - f s ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hst (Subtype.ext (hf s.2 t.2 heq.symm)))
  apply Prod.ext
  · simp only [MobiSpace.q]
    rw [@prodChi_linear_of_ne unitInterval _ ℝ _ ℝ I _ _ _ instI
      (fun s : I ↦ f s) (fun _ : I ↦ (1 : ℝ))
      (fun s t hst heq ↦ hst (Subtype.ext (hf s.2 t.2 (by simpa using heq)))) _
      x s a y t hst]
    have hq_val : (instI.q s a t : ℝ) = (s : ℝ) + (a : ℝ) * ((t : ℝ) - (s : ℝ)) := by
      change (1 - (a : ℝ)) * (s : ℝ) + (a : ℝ) * (t : ℝ) =
        (s : ℝ) + (a : ℝ) * ((t : ℝ) - (s : ℝ))
      ring
    dsimp [smul_eq_mul]
    rw [hq_val, show f s * 1 - f t * 1 = -(f t - f s) by ring]
    field_simp [hft]
    ring
  · apply Subtype.ext
    simp only [MobiSpace.q]
    change (1 - (a : ℝ)) * (s : ℝ) + (a : ℝ) * (t : ℝ) =
      (s : ℝ) + (a : ℝ) * ((t : ℝ) - (s : ℝ))
    ring

/-- Closed-form formula (`\label{exgeneral}`) for `mobiSpaceInjective` when `s = t`. -/
theorem mobiSpaceInjective_apply_eq {f : ℝ → ℝ} {I : Set ℝ} {hI : Convex ℝ I}
    {hf : Set.InjOn f I} (x y : ℝ) (s : I) (a : unitInterval) :
    (mobiSpaceInjective hI hf).q (x, s) a (y, s) =
      (x + (a : ℝ) * (y - x), s) := by
  apply Prod.ext
  · simp only [MobiSpace.q, prodChi, dite_true]
    change (1 - (a : ℝ)) * x + (a : ℝ) * y = x + (a : ℝ) * (y - x)
    ring
  · apply Subtype.ext
    simp only [MobiSpace.q]
    change (1 - (a : ℝ)) * (s : ℝ) + (a : ℝ) * (s : ℝ) = (s : ℝ)
    ring

lemma sq_injOn_Ici : Set.InjOn (fun s : ℝ ↦ s ^ 2) (Set.Ici (0 : ℝ)) :=
  fun s hs t ht heq ↦ by nlinarith [show 0 ≤ s from hs, show 0 ≤ t from ht]

/-- Example 4.2(1) (`\label{ex6}`, Equation (21), `\label{t2}`): `ℝ × Set.Ici (0 : ℝ)` is a
`unitInterval`-mobi space using `f(s) = s²`. -/
@[instance_reducible]
noncomputable def mobiSpaceQuadraticExtraDim :
    MobiSpace unitInterval (ℝ × Set.Ici (0 : ℝ)) :=
  mobiSpaceInjective (convex_Ici (0 : ℝ)) sq_injOn_Ici

/-- Subsection 4.5 (`\label{affineness}`): Example 4.2(1) (`mobiSpaceQuadraticExtraDim`) is not
affine, witnessed by `((0, 0), 1/3, (0, 1))` and `((1, 1), 1/3, (0, 0))` giving
`(5/27, 1/2) ≠ (1/6, 1/2)`. -/
theorem not_affine_quadraticExtraDim :
    ¬ ∃ inst : AffineMobiSpace unitInterval (ℝ × Set.Ici (0 : ℝ)),
      inst.toMobiSpace = mobiSpaceQuadraticExtraDim := by
  rintro ⟨inst, hinst⟩
  let z₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
  let z₁ : Set.Ici (0 : ℝ) := ⟨1, zero_le_one⟩
  let a₃ : unitInterval := ⟨1 / 3, by norm_num⟩
  have haff := inst.space_affine (0, z₀) (1, z₁) (0, z₁) (0, z₀) a₃
  have hq_eq : ∀ p₁ a p₂, inst.q p₁ a p₂ = mobiSpaceQuadraticExtraDim.q p₁ a p₂ :=
    fun p₁ a p₂ ↦ by rw [← hinst]
  simp only [hq_eq] at haff
  have hz01 : z₀ ≠ z₁ := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have h1 : mobiSpaceQuadraticExtraDim.q (0, z₀) a₃ (0, z₁) =
      (0, ⟨1 / 3, by norm_num⟩) := by
    rw [mobiSpaceQuadraticExtraDim, mobiSpaceInjective_apply_ne 0 0 hz01 a₃]
    ext <;> { simp only [z₀, z₁, a₃]; norm_num }
  have h2 : mobiSpaceQuadraticExtraDim.q (1, z₁) a₃ (0, z₀) =
      (4 / 9, ⟨2 / 3, by norm_num⟩) := by
    rw [mobiSpaceQuadraticExtraDim, mobiSpaceInjective_apply_ne 1 0 hz01.symm a₃]
    ext <;> { simp only [z₀, z₁, a₃]; norm_num }
  have h3 : mobiSpaceQuadraticExtraDim.q (0, z₀) half (1, z₁) =
      (1 / 4, ⟨1 / 2, by norm_num⟩) := by
    rw [mobiSpaceQuadraticExtraDim, mobiSpaceInjective_apply_ne 0 1 hz01 half]
    ext <;> { simp only [z₀, z₁]; norm_num }
  have h4 : mobiSpaceQuadraticExtraDim.q (0, z₁) half (0, z₀) =
      (0, ⟨1 / 2, by norm_num⟩) := by
    rw [mobiSpaceQuadraticExtraDim, mobiSpaceInjective_apply_ne 0 0 hz01.symm half]
    ext <;> { simp only [z₀, z₁]; norm_num }
  rw [h1, h2, h3, h4] at haff
  have hz13_23 : (⟨1 / 3, by norm_num⟩ : Set.Ici (0 : ℝ)) ≠ ⟨2 / 3, by norm_num⟩ := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have h5 : mobiSpaceQuadraticExtraDim.q
      (0, ⟨1 / 3, by norm_num⟩) half (4 / 9, ⟨2 / 3, by norm_num⟩) =
      (5 / 27, ⟨1 / 2, by norm_num⟩) := by
    rw [mobiSpaceQuadraticExtraDim, mobiSpaceInjective_apply_ne 0 (4 / 9) hz13_23 half]
    ext <;> norm_num
  have h6 : mobiSpaceQuadraticExtraDim.q
      (1 / 4, ⟨1 / 2, by norm_num⟩) a₃ (0, ⟨1 / 2, by norm_num⟩) =
      (1 / 6, ⟨1 / 2, by norm_num⟩) := by
    rw [mobiSpaceQuadraticExtraDim,
      mobiSpaceInjective_apply_eq (1 / 4) 0 (⟨1 / 2, by norm_num⟩ : Set.Ici (0 : ℝ)) a₃]
    ext
    · simp only [a₃]; norm_num
    · rfl
  rw [h5, h6] at haff
  have hfst := congrArg Prod.fst haff
  norm_num at hfst

/-- Example 4.2(2) (`\label{ex7}`): `ℝ × PosReal` with
`q((x, s), a, (y, t)) = (x + (y - x) * (a * t) / ((1 - a) * s + a * t), s + a * (t - s))`
is an affine `unitInterval`-mobi space. -/
@[instance_reducible]
noncomputable def affineMobiSpaceReciprocalExtraDim :
    AffineMobiSpace unitInterval (ℝ × PosReal) where
  q p₁ a p₂ :=
    (p₁.1 + (p₂.1 - p₁.1) * (((a : ℝ) * p₂.2.1) / ((1 - (a : ℝ)) * p₁.2.1 + (a : ℝ) * p₂.2.1)),
      ⟨(1 - (a : ℝ)) * p₁.2.1 + (a : ℝ) * p₂.2.1, by
        rcases eq_or_lt_of_le a.2.1 with ha0 | ha0
        · rw [← ha0]
          linarith [p₁.2.2]
        · have ha1 : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.2.2
          nlinarith [p₁.2.2, p₂.2.2]⟩)
  space_0 p₁ p₂ := by
    ext
    · change p₁.1 + (p₂.1 - p₁.1) * ((0 : ℝ) * p₂.2.1 / ((1 - 0) * p₁.2.1 + 0 * p₂.2.1)) = p₁.1
      ring
    · change (1 - (0 : ℝ)) * p₁.2.1 + (0 : ℝ) * p₂.2.1 = p₁.2.1
      ring
  space_1 p₁ p₂ := by
    have hp2 : p₂.2.1 ≠ 0 := p₂.2.2.ne'
    ext
    · change p₁.1 + (p₂.1 - p₁.1) * ((1 : ℝ) * p₂.2.1 / ((1 - 1) * p₁.2.1 + 1 * p₂.2.1)) = p₂.1
      field_simp [hp2]
      ring
    · change (1 - (1 : ℝ)) * p₁.2.1 + (1 : ℝ) * p₂.2.1 = p₂.2.1
      ring
  space_idem p₁ a := by
    ext
    · dsimp
      ring
    · dsimp
      ring
  space_cancel {p₁ p₂ p₂'} heq := by
    have hs : p₂.2.1 = p₂'.2.1 := by
      have h2 := congrArg (fun z : ℝ × PosReal ↦ z.2.1) heq
      change (1 - (1 / 2 : ℝ)) * p₁.2.1 + (1 / 2 : ℝ) * p₂.2.1 =
        (1 - (1 / 2 : ℝ)) * p₁.2.1 + (1 / 2 : ℝ) * p₂'.2.1 at h2
      linarith
    have hs_sub : p₂.2 = p₂'.2 := Subtype.ext hs
    have hx := congrArg Prod.fst heq
    dsimp at hx
    rw [hs] at hx
    have hden : (1 - (1 / 2 : ℝ)) * p₁.2.1 + (1 / 2 : ℝ) * p₂'.2.1 ≠ 0 := by
      linarith [p₁.2.2, p₂'.2.2]
    have hp2' : p₂'.2.1 ≠ 0 := p₂'.2.2.ne'
    have hx_eq : p₂.1 = p₂'.1 := by
      have hmul : (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂'.2.1 /
          ((1 - (1 / 2 : ℝ)) * p₁.2.1 + (1 / 2 : ℝ) * p₂'.2.1)) =
        (p₂'.1 - p₁.1) * ((1 / 2 : ℝ) * p₂'.2.1 /
          ((1 - (1 / 2 : ℝ)) * p₁.2.1 + (1 / 2 : ℝ) * p₂'.2.1)) := add_left_cancel hx
      have hfac_ne : (1 / 2 : ℝ) * p₂'.2.1 /
          ((1 - (1 / 2 : ℝ)) * p₁.2.1 + (1 / 2 : ℝ) * p₂'.2.1) ≠ 0 :=
        div_ne_zero (mul_ne_zero (by norm_num) hp2') hden
      have hsub := mul_right_cancel₀ hfac_ne hmul
      linarith
    exact Prod.ext hx_eq hs_sub
  space_homo p₁ p₂ a b c := by
    set d_a := (1 - (a : ℝ)) * p₁.2.1 + (a : ℝ) * p₂.2.1
    set d_c := (1 - (c : ℝ)) * p₁.2.1 + (c : ℝ) * p₂.2.1
    set d_p := (1 - ((p a b c : unitInterval) : ℝ)) * p₁.2.1 +
      ((p a b c : unitInterval) : ℝ) * p₂.2.1
    have hda_pos : 0 < d_a := by
      dsimp [d_a]
      rcases eq_or_lt_of_le a.2.1 with ha0 | ha0
      · rw [← ha0]; linarith [p₁.2.2]
      · have ha1 : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.2.2
        nlinarith [p₁.2.2, p₂.2.2]
    have hdc_pos : 0 < d_c := by
      dsimp [d_c]
      rcases eq_or_lt_of_le c.2.1 with hc0 | hc0
      · rw [← hc0]; linarith [p₁.2.2]
      · have hc1 : 0 ≤ 1 - (c : ℝ) := sub_nonneg.mpr c.2.2
        nlinarith [p₁.2.2, p₂.2.2]
    have hd_a : d_a ≠ 0 := hda_pos.ne'
    have hd_c : d_c ≠ 0 := hdc_pos.ne'
    have hd_mid_eq : (1 - (b : ℝ)) * d_a + (b : ℝ) * d_c = d_p := by
      dsimp [d_a, d_c, d_p]; ring
    have hd_p : d_p ≠ 0 := by
      rw [← hd_mid_eq]
      rcases eq_or_lt_of_le b.2.1 with hb0 | hb0
      · rw [← hb0]; simp [hd_a]
      · have hb1 : 0 ≤ 1 - (b : ℝ) := sub_nonneg.mpr b.2.2
        have hpos : 0 < (1 - (b : ℝ)) * d_a + (b : ℝ) * d_c := by nlinarith
        exact hpos.ne'
    apply Prod.ext
    · change (p₁.1 + (p₂.1 - p₁.1) * ((a : ℝ) * p₂.2.1 / d_a)) +
          ((p₁.1 + (p₂.1 - p₁.1) * ((c : ℝ) * p₂.2.1 / d_c)) -
            (p₁.1 + (p₂.1 - p₁.1) * ((a : ℝ) * p₂.2.1 / d_a))) *
            ((b : ℝ) * d_c / ((1 - (b : ℝ)) * d_a + (b : ℝ) * d_c)) =
        p₁.1 + (p₂.1 - p₁.1) * (((p a b c : unitInterval) : ℝ) * p₂.2.1 / d_p)
      rw [hd_mid_eq]
      field_simp [hd_a, hd_c, hd_p]
      dsimp [d_a, d_c, d_p]
      ring
    · apply Subtype.ext
      exact hd_mid_eq
  space_affine p₁ p₂ r₁ r₂ a := by
    have ha0 : 0 ≤ (a : ℝ) := a.2.1
    have ha1 : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.2.2
    set d₁ := (1 - (a : ℝ)) * p₁.2.1 + (a : ℝ) * r₁.2.1
    set d₂ := (1 - (a : ℝ)) * p₂.2.1 + (a : ℝ) * r₂.2.1
    set dp := (1 - (1 / 2 : ℝ)) * p₁.2.1 + (1 / 2 : ℝ) * p₂.2.1
    set dr := (1 - (1 / 2 : ℝ)) * r₁.2.1 + (1 / 2 : ℝ) * r₂.2.1
    have hd1 : d₁ ≠ 0 := by
      dsimp [d₁]
      rcases eq_or_lt_of_le ha0 with ha0' | ha0'
      · rw [← ha0']; linarith [p₁.2.2]
      · nlinarith [p₁.2.2, r₁.2.2]
    have hd2 : d₂ ≠ 0 := by
      dsimp [d₂]
      rcases eq_or_lt_of_le ha0 with ha0' | ha0'
      · rw [← ha0']; linarith [p₂.2.2]
      · nlinarith [p₂.2.2, r₂.2.2]
    have hdp : dp ≠ 0 := by dsimp [dp]; linarith [p₁.2.2, p₂.2.2]
    have hdr : dr ≠ 0 := by dsimp [dr]; linarith [r₁.2.2, r₂.2.2]
    have hdl : (1 - (1 / 2 : ℝ)) * d₁ + (1 / 2 : ℝ) * d₂ ≠ 0 := by
      have hd1_pos : 0 < d₁ := lt_of_le_of_ne (by dsimp [d₁]; nlinarith [p₁.2.2, r₁.2.2]) hd1.symm
      have hd2_pos : 0 < d₂ := lt_of_le_of_ne (by dsimp [d₂]; nlinarith [p₂.2.2, r₂.2.2]) hd2.symm
      linarith
    have hdu : (1 - (a : ℝ)) * dp + (a : ℝ) * dr ≠ 0 := by
      have hdp_pos : 0 < dp := by dsimp [dp]; linarith [p₁.2.2, p₂.2.2]
      have hdr_pos : 0 < dr := by dsimp [dr]; linarith [r₁.2.2, r₂.2.2]
      rcases eq_or_lt_of_le ha0 with ha0' | ha0'
      · rw [← ha0']; linarith
      · nlinarith
    have hden_eq :
        (1 - (1 / 2 : ℝ)) * d₁ + (1 / 2 : ℝ) * d₂ = (1 - (a : ℝ)) * dp + (a : ℝ) * dr := by
      dsimp [d₁, d₂, dp, dr]; ring
    apply Prod.ext
    · change (p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁)) +
          ((p₂.1 + (r₂.1 - p₂.1) * ((a : ℝ) * r₂.2.1 / d₂)) -
            (p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁))) *
            ((1 / 2 : ℝ) * d₂ / ((1 - (1 / 2 : ℝ)) * d₁ + (1 / 2 : ℝ) * d₂)) =
        (p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp)) +
          ((r₁.1 + (r₂.1 - r₁.1) * ((1 / 2 : ℝ) * r₂.2.1 / dr)) -
            (p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp))) *
            ((a : ℝ) * dr / ((1 - (a : ℝ)) * dp + (a : ℝ) * dr))
      rw [← hden_eq]
      set dl := (1 - (1 / 2 : ℝ)) * d₁ + (1 / 2 : ℝ) * d₂
      have h1 : (p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁)) * d₁ =
          (1 - (a : ℝ)) * p₁.1 * p₁.2.1 + (a : ℝ) * r₁.1 * r₁.2.1 := by
        field_simp [hd1]; dsimp [d₁]; ring
      have h2 : (p₂.1 + (r₂.1 - p₂.1) * ((a : ℝ) * r₂.2.1 / d₂)) * d₂ =
          (1 - (a : ℝ)) * p₂.1 * p₂.2.1 + (a : ℝ) * r₂.1 * r₂.2.1 := by
        field_simp [hd2]; dsimp [d₂]; ring
      have hp : (p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp)) * dp =
          (1 / 2 : ℝ) * (p₁.1 * p₁.2.1 + p₂.1 * p₂.2.1) := by
        field_simp [hdp]; dsimp [dp]; ring
      have hr : (r₁.1 + (r₂.1 - r₁.1) * ((1 / 2 : ℝ) * r₂.2.1 / dr)) * dr =
          (1 / 2 : ℝ) * (r₁.1 * r₁.2.1 + r₂.1 * r₂.2.1) := by
        field_simp [hdr]; dsimp [dr]; ring
      have hlhs : ((p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁)) +
          ((p₂.1 + (r₂.1 - p₂.1) * ((a : ℝ) * r₂.2.1 / d₂)) -
            (p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁))) *
            ((1 / 2 : ℝ) * d₂ / dl)) * dl =
          (1 / 2 : ℝ) * ((1 - (a : ℝ)) * p₁.1 * p₁.2.1 + (a : ℝ) * r₁.1 * r₁.2.1 +
            ((1 - (a : ℝ)) * p₂.1 * p₂.2.1 + (a : ℝ) * r₂.1 * r₂.2.1)) := by
        calc
          ((p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁)) +
              ((p₂.1 + (r₂.1 - p₂.1) * ((a : ℝ) * r₂.2.1 / d₂)) -
                (p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁))) *
                ((1 / 2 : ℝ) * d₂ / dl)) * dl
            = (p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁)) * (dl - (1 / 2 : ℝ) * d₂) +
                (p₂.1 + (r₂.1 - p₂.1) * ((a : ℝ) * r₂.2.1 / d₂)) * ((1 / 2 : ℝ) * d₂) := by
              field_simp [hdl]; ring
          _ = (1 / 2 : ℝ) * ((p₁.1 + (r₁.1 - p₁.1) * ((a : ℝ) * r₁.2.1 / d₁)) * d₁) +
                (1 / 2 : ℝ) * ((p₂.1 + (r₂.1 - p₂.1) * ((a : ℝ) * r₂.2.1 / d₂)) * d₂) := by
              have hdl' : dl - (1 / 2 : ℝ) * d₂ = (1 / 2 : ℝ) * d₁ := by dsimp [dl]; ring
              rw [hdl']; ring
          _ = _ := by rw [h1, h2]; ring
      have hrhs : ((p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp)) +
          ((r₁.1 + (r₂.1 - r₁.1) * ((1 / 2 : ℝ) * r₂.2.1 / dr)) -
            (p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp))) *
            ((a : ℝ) * dr / dl)) * dl =
          (1 / 2 : ℝ) * ((1 - (a : ℝ)) * p₁.1 * p₁.2.1 + (a : ℝ) * r₁.1 * r₁.2.1 +
            ((1 - (a : ℝ)) * p₂.1 * p₂.2.1 + (a : ℝ) * r₂.1 * r₂.2.1)) := by
        calc
          ((p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp)) +
              ((r₁.1 + (r₂.1 - r₁.1) * ((1 / 2 : ℝ) * r₂.2.1 / dr)) -
                (p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp))) *
                ((a : ℝ) * dr / dl)) * dl
            = (p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp)) * (dl - (a : ℝ) * dr) +
                (r₁.1 + (r₂.1 - r₁.1) * ((1 / 2 : ℝ) * r₂.2.1 / dr)) * ((a : ℝ) * dr) := by
              field_simp [hdl]; ring
          _ = (1 - (a : ℝ)) * ((p₁.1 + (p₂.1 - p₁.1) * ((1 / 2 : ℝ) * p₂.2.1 / dp)) * dp) +
                (a : ℝ) * ((r₁.1 + (r₂.1 - r₁.1) * ((1 / 2 : ℝ) * r₂.2.1 / dr)) * dr) := by
              have hdl' : dl - (a : ℝ) * dr = (1 - (a : ℝ)) * dp := by
                rw [hden_eq]; ring
              rw [hdl']; ring
          _ = _ := by rw [hp, hr]; ring
      exact mul_right_cancel₀ hdl (hlhs.trans hrhs.symm)
    · apply Subtype.ext
      exact hden_eq

lemma cube_injOn_univ : Set.InjOn (fun s : ℝ ↦ s ^ 3) Set.univ :=
  fun s _ t _ heq ↦ by
    have hfac : (s - t) * (s ^ 2 + s * t + t ^ 2) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hst | hquad
    · exact sub_eq_zero.mp hst
    · have hsum : (s + t / 2) ^ 2 + 3 / 4 * t ^ 2 = 0 := by linear_combination hquad
      have ht : t = 0 := by nlinarith
      have hs : s = 0 := by nlinarith
      rw [hs, ht]

/-- Example 4.2(3) (`\label{ex8}`): `ℝ × ℝ` is a `unitInterval`-mobi space using `f(s) = s³`. -/
@[instance_reducible]
noncomputable def mobiSpaceCubicExtraDim :
    MobiSpace unitInterval (ℝ × (Set.univ : Set ℝ)) :=
  mobiSpaceInjective convex_univ cube_injOn_univ

/-- Subsection 4.5 (`\label{affineness}`): Example 4.2(3) (`mobiSpaceCubicExtraDim`) is not
affine, witnessed by `((0, 0), 1/3, (0, 1))` and `((1, 1), 1/3, (0, 0))` giving
`(19/189, 1/2) ≠ (1/12, 1/2)`. -/
theorem not_affine_cubicExtraDim :
    ¬ ∃ inst : AffineMobiSpace unitInterval (ℝ × (Set.univ : Set ℝ)),
      inst.toMobiSpace = mobiSpaceCubicExtraDim := by
  rintro ⟨inst, hinst⟩
  let z₀ : (Set.univ : Set ℝ) := ⟨0, trivial⟩
  let z₁ : (Set.univ : Set ℝ) := ⟨1, trivial⟩
  let a₃ : unitInterval := ⟨1 / 3, by norm_num⟩
  have haff := inst.space_affine (0, z₀) (1, z₁) (0, z₁) (0, z₀) a₃
  have hq_eq : ∀ p₁ a p₂, inst.q p₁ a p₂ = mobiSpaceCubicExtraDim.q p₁ a p₂ :=
    fun p₁ a p₂ ↦ by rw [← hinst]
  simp only [hq_eq] at haff
  have hz01 : z₀ ≠ z₁ := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have h1 : mobiSpaceCubicExtraDim.q (0, z₀) a₃ (0, z₁) =
      (0, ⟨1 / 3, trivial⟩) := by
    rw [mobiSpaceCubicExtraDim, mobiSpaceInjective_apply_ne 0 0 hz01 a₃]
    ext <;> { simp only [z₀, z₁, a₃]; norm_num }
  have h2 : mobiSpaceCubicExtraDim.q (1, z₁) a₃ (0, z₀) =
      (8 / 27, ⟨2 / 3, trivial⟩) := by
    rw [mobiSpaceCubicExtraDim, mobiSpaceInjective_apply_ne 1 0 hz01.symm a₃]
    ext <;> { simp only [z₀, z₁, a₃]; norm_num }
  have h3 : mobiSpaceCubicExtraDim.q (0, z₀) half (1, z₁) =
      (1 / 8, ⟨1 / 2, trivial⟩) := by
    rw [mobiSpaceCubicExtraDim, mobiSpaceInjective_apply_ne 0 1 hz01 half]
    ext <;> { simp only [z₀, z₁]; norm_num }
  have h4 : mobiSpaceCubicExtraDim.q (0, z₁) half (0, z₀) =
      (0, ⟨1 / 2, trivial⟩) := by
    rw [mobiSpaceCubicExtraDim, mobiSpaceInjective_apply_ne 0 0 hz01.symm half]
    ext <;> { simp only [z₀, z₁]; norm_num }
  rw [h1, h2, h3, h4] at haff
  have hz13_23 : (⟨1 / 3, trivial⟩ : (Set.univ : Set ℝ)) ≠ ⟨2 / 3, trivial⟩ := by
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  have h5 : mobiSpaceCubicExtraDim.q (0, ⟨1 / 3, trivial⟩) half (8 / 27, ⟨2 / 3, trivial⟩) =
      (19 / 189, ⟨1 / 2, trivial⟩) := by
    rw [mobiSpaceCubicExtraDim, mobiSpaceInjective_apply_ne 0 (8 / 27) hz13_23 half]
    ext <;> norm_num
  have h6 : mobiSpaceCubicExtraDim.q (1 / 8, ⟨1 / 2, trivial⟩) a₃ (0, ⟨1 / 2, trivial⟩) =
      (1 / 12, ⟨1 / 2, trivial⟩) := by
    rw [mobiSpaceCubicExtraDim,
      mobiSpaceInjective_apply_eq (1 / 8) 0 (⟨1 / 2, trivial⟩ : (Set.univ : Set ℝ)) a₃]
    ext
    · simp only [a₃]; norm_num
    · rfl
  rw [h5, h6] at haff
  have hfst := congrArg Prod.fst haff
  norm_num at hfst

end ExtraDimExamples

section LozengeExample

/-- The lozenge carrier `A = {(t₁, t₂) ∈ ℝ² | |t₂| ≤ t₁ ≤ 1 - |t₂|}` (Subsection 4.4,
`\label{ex12}`). -/
abbrev Lozenge : Type := {p : ℝ × ℝ // |p.2| ≤ p.1 ∧ p.1 ≤ 1 - |p.2|}

private lemma mem_lozenge_iff (p : ℝ × ℝ) :
    (|p.2| ≤ p.1 ∧ p.1 ≤ 1 - |p.2|) ↔
      (0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 1 ∧ 0 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have habs1 := abs_le.mp h1
    have habs2 : -|p.2| ≤ p.2 ∧ p.2 ≤ |p.2| := ⟨neg_abs_le p.2, le_abs_self p.2⟩
    refine ⟨by linarith [habs1.1], by linarith [habs2.2],
      by linarith [habs1.2], by linarith [habs2.1]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [abs_le]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have h4' : |p.2| ≤ 1 - p.1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Subsection 4.4 (`\label{ex12}`, `\label{ex_lozenge}`): the lozenge set
`A = {(t₁, t₂) ∈ ℝ² | |t₂| ≤ t₁ ≤ 1 - |t₂|}` forms a mobi algebra with `zero = (0, 0)`,
`half = (1/2, 0)`, `one = (1, 0)`, and
`p(a, b, c) = (a₁ - b₁ a₁ - b₂ a₂ + b₁ c₁ + b₂ c₂, a₂ - b₁ a₂ - b₂ a₁ + b₁ c₂ + b₂ c₁)`. -/
noncomputable instance instMobiAlgebraLozenge : MobiAlgebra Lozenge where
  p a b c :=
    ⟨(a.1.1 - b.1.1 * a.1.1 - b.1.2 * a.1.2 + b.1.1 * c.1.1 + b.1.2 * c.1.2,
      a.1.2 - b.1.1 * a.1.2 - b.1.2 * a.1.1 + b.1.1 * c.1.2 + b.1.2 * c.1.1), by
      rw [mem_lozenge_iff]
      obtain ⟨ha1, ha2, ha3, ha4⟩ := (mem_lozenge_iff a.1).mp a.2
      obtain ⟨hb1, hb2, hb3, hb4⟩ := (mem_lozenge_iff b.1).mp b.2
      obtain ⟨hc1, hc2, hc3, hc4⟩ := (mem_lozenge_iff c.1).mp c.2
      have hplus : (a.1.1 - b.1.1 * a.1.1 - b.1.2 * a.1.2 + b.1.1 * c.1.1 + b.1.2 * c.1.2) +
          (a.1.2 - b.1.1 * a.1.2 - b.1.2 * a.1.1 + b.1.1 * c.1.2 + b.1.2 * c.1.1) =
          (1 - (b.1.1 + b.1.2)) * (a.1.1 + a.1.2) + (b.1.1 + b.1.2) * (c.1.1 + c.1.2) := by ring
      have hminus : (a.1.1 - b.1.1 * a.1.1 - b.1.2 * a.1.2 + b.1.1 * c.1.1 + b.1.2 * c.1.2) -
          (a.1.2 - b.1.1 * a.1.2 - b.1.2 * a.1.1 + b.1.1 * c.1.2 + b.1.2 * c.1.1) =
          (1 - (b.1.1 - b.1.2)) * (a.1.1 - a.1.2) + (b.1.1 - b.1.2) * (c.1.1 - c.1.2) := by ring
      rw [hplus, hminus]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩⟩
  zero := ⟨(0, 0), by norm_num⟩
  half := ⟨(1 / 2, 0), by norm_num⟩
  one := ⟨(1, 0), by norm_num⟩
  alg_mu := by
    apply Subtype.ext
    ext <;> norm_num
  alg_01 a := by
    apply Subtype.ext
    ext <;> dsimp <;> ring
  alg_idem a b := by
    apply Subtype.ext
    ext <;> dsimp <;> ring
  alg_0 a b := by
    apply Subtype.ext
    ext <;> dsimp <;> ring
  alg_1 a b := by
    apply Subtype.ext
    ext <;> dsimp <;> ring
  alg_cancel {a b₁ b₂} h := by
    apply Subtype.ext
    have h1 := congrArg (fun z : Lozenge ↦ z.1.1) h
    have h2 := congrArg (fun z : Lozenge ↦ z.1.2) h
    dsimp at h1 h2
    ext <;> linarith
  alg_homo a b c₁ c₂ c₃ := by
    apply Subtype.ext
    ext <;> dsimp <;> ring
  alg_medial a₁ a₂ b₁ b₂ c := by
    apply Subtype.ext
    ext <;> dsimp <;> ring

/-- Subsection 4.4 (`\label{ex12}`, `\label{ex_lozenge}`): for `h = 1` or `h = -1`, `unitInterval`
is an affine `Lozenge`-mobi space under `q(x, (t, s), y) = (1 - t - h s) x + (t + h s) y`. -/
@[instance_reducible]
noncomputable def affineMobiSpaceUnitIntervalLozenge {h : ℝ} (hh : h = 1 ∨ h = -1) :
    AffineMobiSpace Lozenge unitInterval where
  q x a y :=
    ⟨(1 - a.1.1 - h * a.1.2) * (x : ℝ) + (a.1.1 + h * a.1.2) * (y : ℝ), by
      obtain ⟨ha1, ha2, ha3, ha4⟩ := (mem_lozenge_iff a.1).mp a.2
      have h0 : 0 ≤ a.1.1 + h * a.1.2 := by
        rcases hh with rfl | rfl <;> linarith
      have h1 : a.1.1 + h * a.1.2 ≤ 1 := by
        rcases hh with rfl | rfl <;> linarith
      have hx0 : 0 ≤ (x : ℝ) := x.2.1
      have hx1 : (x : ℝ) ≤ 1 := x.2.2
      have hy0 : 0 ≤ (y : ℝ) := y.2.1
      have hy1 : (y : ℝ) ≤ 1 := y.2.2
      constructor <;> nlinarith⟩
  space_0 x y := by
    apply Subtype.ext
    change (1 - 0 - h * 0) * (x : ℝ) + (0 + h * 0) * (y : ℝ) = (x : ℝ)
    ring
  space_1 x y := by
    apply Subtype.ext
    change (1 - 1 - h * 0) * (x : ℝ) + (1 + h * 0) * (y : ℝ) = (y : ℝ)
    ring
  space_idem x a := by
    apply Subtype.ext
    dsimp
    ring
  space_cancel {x y₁ y₂} heq := by
    apply Subtype.ext
    have hval := congrArg Subtype.val heq
    change (1 - (1 / 2 : ℝ) - h * 0) * (x : ℝ) + ((1 / 2 : ℝ) + h * 0) * (y₁ : ℝ) =
      (1 - (1 / 2 : ℝ) - h * 0) * (x : ℝ) + ((1 / 2 : ℝ) + h * 0) * (y₂ : ℝ) at hval
    linarith
  space_homo x y a b c := by
    apply Subtype.ext
    rcases hh with rfl | rfl <;> { dsimp [p, instMobiAlgebraLozenge]; ring }
  space_affine x₁ x₂ y₁ y₂ a := by
    apply Subtype.ext
    dsimp
    ring

end LozengeExample

end Papers.arxiv_2102_02692

end
