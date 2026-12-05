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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2102_02692.MobiSpace

/-!
# Product Constructions and Extra-Dimension Theorem

This module formalizes Section 6 (`\label{sec6}`, Propositions `General-Example` and
`Linear Example`) and Theorem 3.2 (`\label{thm:extra dim}`) of Fatelo and Martins-Ferreira,
*Mobility spaces and geodesics for the n-sphere* (`arXiv:2102.02692v1`), together with the
canonical affine mobi space structure on real vector spaces and their convex subsets.

## Main declarations

- `Papers.arxiv_2102_02692.instAffineMobiSpaceRealModule`: canonical affine `unitInterval`-mobi
  space structure `q(x, a, y) = (1 - a) • x + a • y` on any real vector space (`\label{ex1}`).
- `Papers.arxiv_2102_02692.affineMobiSpaceConvexSet`: canonical affine `unitInterval`-mobi
  space structure on any convex subset `I : Set V` of a real vector space.
- `Papers.arxiv_2102_02692.MobiSpace.prodOfUniqueSolve`: Proposition 6.1
  (`\label{General-Example}`), constructing an `A`-mobi space on `X × Y` from a map
  `h : U → Y → V → X` with unique solutions for `y₁ ≠ y₂`.
- `Papers.arxiv_2102_02692.MobiSpace.prodOfLinear`: Proposition 6.2 (`\label{Linear Example}`),
  the linear specialization `h(α, y, β) = f(y) • α + g(y) • β - K(y)` over a field `F`.
- `Papers.arxiv_2102_02692.MobiSpace.extraDim`: Theorem 3.2 (`\label{thm:extra dim}`), the
  extra-dimension construction on `V × I` over `unitInterval`.

## Source correspondence

- Subsection 4.1 (`\label{ex1}`)
- Section 6 Proposition 6.1 (`\label{General-Example}`, `\label{system_h}`, `\label{alpha-beta}`,
  `\label{chi}`)
- Section 6 Proposition 6.2 (`\label{Linear Example}`, `\label{system}`)
- Section 3 Theorem 3.2 (`\label{thm:extra dim}`, `\label{matrix3.2}`)
-/

@[expose] public section

namespace Papers.arxiv_2102_02692

open MobiAlgebra MobiSpace

section CanonicalConvex

/-- Any real vector space `V` is an affine `unitInterval`-mobi space with
`q(x, a, y) = (1 - a) • x + a • y` (`\label{ex1}`). -/
noncomputable instance instAffineMobiSpaceRealModule (V : Type*)
    [AddCommGroup V] [Module ℝ V] : AffineMobiSpace unitInterval V where
  q x a y := (1 - (a : ℝ)) • x + (a : ℝ) • y
  space_0 x y := by
    change (1 - (0 : ℝ)) • x + (0 : ℝ) • y = x
    simp
  space_1 x y := by
    change (1 - (1 : ℝ)) • x + (1 : ℝ) • y = y
    simp
  space_idem x a := by
    rw [← add_smul, sub_add_cancel, one_smul]
  space_cancel {x y₁ y₂} h := by
    change (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y₁ =
      (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y₂ at h
    have h1 : (1 / 2 : ℝ) • y₁ = (1 / 2 : ℝ) • y₂ := add_left_cancel h
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • y₁) = (2 : ℝ) • ((1 / 2 : ℝ) • y₂) :=
      congrArg ((2 : ℝ) • ·) h1
    simpa [smul_smul] using h2
  space_homo x y a b c := by
    change (1 - (b : ℝ)) • ((1 - (a : ℝ)) • x + (a : ℝ) • y) +
        (b : ℝ) • ((1 - (c : ℝ)) • x + (c : ℝ) • y) =
      (1 - ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ))) • x +
        ((1 - (b : ℝ)) * (a : ℝ) + (b : ℝ) * (c : ℝ)) • y
    module
  space_affine x₁ x₂ y₁ y₂ a := by
    change (1 - (1 / 2 : ℝ)) • ((1 - (a : ℝ)) • x₁ + (a : ℝ) • y₁) +
        (1 / 2 : ℝ) • ((1 - (a : ℝ)) • x₂ + (a : ℝ) • y₂) =
      (1 - (a : ℝ)) • ((1 - (1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂) +
        (a : ℝ) • ((1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • y₂)
    module

/-- Evaluation of `MobiSpace.q` on a real vector space over `unitInterval`. -/
@[simp]
theorem realModule_mobiQ_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x y : V) (a : unitInterval) :
    MobiSpace.q (A := unitInterval) x a y = (1 - (a : ℝ)) • x + (a : ℝ) • y :=
  rfl

/-- Any convex subset `I : Set V` of a real vector space inherits an affine
`unitInterval`-mobi space structure. -/
@[instance_reducible]
noncomputable def affineMobiSpaceConvexSet {V : Type*} [AddCommGroup V] [Module ℝ V]
    {I : Set V} (hI : Convex ℝ I) : AffineMobiSpace unitInterval I where
  q x a y :=
    ⟨(1 - (a : ℝ)) • (x : V) + (a : ℝ) • (y : V),
      hI x.2 y.2 (sub_nonneg.mpr a.2.2) a.2.1 (sub_add_cancel 1 (a : ℝ))⟩
  space_0 x y := by
    apply Subtype.ext
    exact (instAffineMobiSpaceRealModule V).space_0 x y
  space_1 x y := by
    apply Subtype.ext
    exact (instAffineMobiSpaceRealModule V).space_1 x y
  space_idem x a := by
    apply Subtype.ext
    exact (instAffineMobiSpaceRealModule V).space_idem x a
  space_cancel {x y₁ y₂} h := by
    apply Subtype.ext
    exact (instAffineMobiSpaceRealModule V).space_cancel (congrArg Subtype.val h)
  space_homo x y a b c := by
    apply Subtype.ext
    exact (instAffineMobiSpaceRealModule V).space_homo x y a b c
  space_affine x₁ x₂ y₁ y₂ a := by
    apply Subtype.ext
    exact (instAffineMobiSpaceRealModule V).space_affine x₁ x₂ y₁ y₂ a

end CanonicalConvex

namespace MobiSpace

section GeneralExample

variable {A : Type*} [MobiAlgebra A]
variable {X Y U V : Type*} [MobiSpace A X] [MobiSpace A Y]

local notation "q(" x ", " a ", " y ")" => MobiSpace.q (A := A) x a y

/-- Unique solvability hypothesis (`\label{system_h}`) for Proposition 6.1: for every
`x₁, x₂ ∈ X` and `y₁ ≠ y₂` in `Y`, there exists a unique `(α, β) ∈ U × V` solving
`h α y₁ β = x₁` and `h α y₂ β = x₂`. -/
def HasUniqueTwoPointSolve (h : U → Y → V → X) : Prop :=
  ∀ (x₁ x₂ : X) (y₁ y₂ : Y), y₁ ≠ y₂ →
    ∃! uv : U × V, h uv.1 y₁ uv.2 = x₁ ∧ h uv.1 y₂ uv.2 = x₂

/-- First parameter `α(x₁, y₁, x₂, y₂)` (`\label{alpha-beta}`) extracted from unique solvability. -/
noncomputable def prodAlpha {h : U → Y → V → X} (hh : HasUniqueTwoPointSolve h)
    (x₁ : X) (y₁ : Y) (x₂ : X) (y₂ : Y) (hy : y₁ ≠ y₂) : U :=
  (hh x₁ x₂ y₁ y₂ hy).choose.1

/-- Second parameter `β(x₁, y₁, x₂, y₂)` (`\label{alpha-beta}`) extracted from unique
solvability. -/
noncomputable def prodBeta {h : U → Y → V → X} (hh : HasUniqueTwoPointSolve h)
    (x₁ : X) (y₁ : Y) (x₂ : X) (y₂ : Y) (hy : y₁ ≠ y₂) : V :=
  (hh x₁ x₂ y₁ y₂ hy).choose.2

/-- First interpolation equation `h(α, y₁, β) = x₁`. -/
theorem prodAlpha_beta_spec_left {h : U → Y → V → X} (hh : HasUniqueTwoPointSolve h)
    (x₁ : X) (y₁ : Y) (x₂ : X) (y₂ : Y) (hy : y₁ ≠ y₂) :
    h (prodAlpha hh x₁ y₁ x₂ y₂ hy) y₁ (prodBeta hh x₁ y₁ x₂ y₂ hy) = x₁ :=
  (hh x₁ x₂ y₁ y₂ hy).choose_spec.1.1

/-- Second interpolation equation `h(α, y₂, β) = x₂`. -/
theorem prodAlpha_beta_spec_right {h : U → Y → V → X} (hh : HasUniqueTwoPointSolve h)
    (x₁ : X) (y₁ : Y) (x₂ : X) (y₂ : Y) (hy : y₁ ≠ y₂) :
    h (prodAlpha hh x₁ y₁ x₂ y₂ hy) y₂ (prodBeta hh x₁ y₁ x₂ y₂ hy) = x₂ :=
  (hh x₁ x₂ y₁ y₂ hy).choose_spec.1.2

/-- Uniqueness of `(prodAlpha, prodBeta)` for any solution `(u, v)` of the two-point system. -/
theorem prodAlpha_beta_unique {h : U → Y → V → X} (hh : HasUniqueTwoPointSolve h)
    {x₁ x₂ : X} {y₁ y₂ : Y} (hy : y₁ ≠ y₂) {u : U} {v : V}
    (h1 : h u y₁ v = x₁) (h2 : h u y₂ v = x₂) :
    u = prodAlpha hh x₁ y₁ x₂ y₂ hy ∧ v = prodBeta hh x₁ y₁ x₂ y₂ hy := by
  have heq : (u, v) = (hh x₁ x₂ y₁ y₂ hy).choose :=
    (hh x₁ x₂ y₁ y₂ hy).choose_spec.2 (u, v) ⟨h1, h2⟩
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- First-coordinate interpolation map `χ` (`\label{chi}`) of Proposition 6.1. -/
noncomputable def prodChi {h : U → Y → V → X} (hh : HasUniqueTwoPointSolve h)
    (x₁ : X) (y₁ : Y) (a : A) (x₂ : X) (y₂ : Y) : X :=
  @dite _ (y₁ = y₂) (Classical.propDecidable _)
    (fun _ ↦ q(x₁, a, x₂))
    (fun hy ↦ h (prodAlpha hh x₁ y₁ x₂ y₂ hy) (q(y₁, a, y₂)) (prodBeta hh x₁ y₁ x₂ y₂ hy))

/-- Proposition 6.1 (`\label{General-Example}`): if `(X, q_X)` and `(Y, q_Y)` are `A`-mobi spaces
and `h : U → Y → V → X` has unique two-point solutions for `y₁ ≠ y₂`, then `(X × Y, q)` is an
`A`-mobi space with `q((x₁, y₁), a, (x₂, y₂)) = (χ(x₁, y₁, a, x₂, y₂), q_Y(y₁, a, y₂))`. -/
@[instance_reducible]
noncomputable def prodOfUniqueSolve {h : U → Y → V → X} (hh : HasUniqueTwoPointSolve h) :
    MobiSpace A (X × Y) where
  q p₁ a p₂ := (prodChi hh p₁.1 p₁.2 a p₂.1 p₂.2, q(p₁.2, a, p₂.2))
  space_0 p₁ p₂ := by
    rcases p₁ with ⟨x₁, y₁⟩
    rcases p₂ with ⟨x₂, y₂⟩
    apply Prod.ext
    · dsimp [prodChi]
      by_cases hy : y₁ = y₂
      · rw [dite_eq_left hy]
        exact space_0 x₁ x₂
      · rw [dite_eq_right hy, space_0 y₁ y₂]
        exact prodAlpha_beta_spec_left hh x₁ y₁ x₂ y₂ hy
    · exact space_0 y₁ y₂
  space_1 p₁ p₂ := by
    rcases p₁ with ⟨x₁, y₁⟩
    rcases p₂ with ⟨x₂, y₂⟩
    apply Prod.ext
    · dsimp [prodChi]
      by_cases hy : y₁ = y₂
      · rw [dite_eq_left hy]
        exact space_1 x₁ x₂
      · rw [dite_eq_right hy, space_1 y₁ y₂]
        exact prodAlpha_beta_spec_right hh x₁ y₁ x₂ y₂ hy
    · exact space_1 y₁ y₂
  space_idem p₁ a := by
    rcases p₁ with ⟨x₁, y₁⟩
    apply Prod.ext
    · dsimp [prodChi]
      rw [dite_eq_left rfl]
      exact space_idem x₁ a
    · exact space_idem y₁ a
  space_cancel {p₁ p₂ p₂'} heq := by
    rcases p₁ with ⟨x₁, y₁⟩
    rcases p₂ with ⟨x₂, y₂⟩
    rcases p₂' with ⟨x₂', y₂'⟩
    have hy_eq : y₂ = y₂' := space_cancel (congrArg Prod.snd heq)
    subst hy_eq
    have hx_eq : prodChi hh x₁ y₁ half x₂ y₂ = prodChi hh x₁ y₁ half x₂' y₂ :=
      congrArg Prod.fst heq
    suffices hx2 : x₂ = x₂' by rw [hx2]
    dsimp [prodChi] at hx_eq
    by_cases hy : y₁ = y₂
    · rw [dite_eq_left hy, dite_eq_left hy] at hx_eq
      exact space_cancel hx_eq
    · rw [dite_eq_right hy, dite_eq_right hy] at hx_eq
      have hymid : y₁ ≠ q(y₁, half, y₂) := by
        intro hmid
        have hself : q(y₁, half, y₁) = y₁ := space_idem y₁ half
        exact hy (space_cancel (hmid.symm.trans hself.symm)).symm
      set α := prodAlpha hh x₁ y₁ x₂ y₂ hy
      set β := prodBeta hh x₁ y₁ x₂ y₂ hy
      set α' := prodAlpha hh x₁ y₁ x₂' y₂ hy
      set β' := prodBeta hh x₁ y₁ x₂' y₂ hy
      have hu := prodAlpha_beta_unique hh hymid
        (u := α') (v := β')
        (prodAlpha_beta_spec_left hh x₁ y₁ x₂' y₂ hy)
        hx_eq.symm
      have hu0 := prodAlpha_beta_unique hh hymid
        (u := α) (v := β)
        (prodAlpha_beta_spec_left hh x₁ y₁ x₂ y₂ hy)
        rfl
      have hα : α' = α := hu.1.trans hu0.1.symm
      have hβ : β' = β := hu.2.trans hu0.2.symm
      calc
        x₂ = h α y₂ β := (prodAlpha_beta_spec_right hh x₁ y₁ x₂ y₂ hy).symm
        _ = h α' y₂ β' := by rw [hα, hβ]
        _ = x₂' := prodAlpha_beta_spec_right hh x₁ y₁ x₂' y₂ hy
  space_homo p₁ p₂ a b c := by
    rcases p₁ with ⟨x₁, y₁⟩
    rcases p₂ with ⟨x₂, y₂⟩
    apply Prod.ext
    · dsimp [prodChi]
      by_cases hy : y₁ = y₂
      · subst hy
        simp [space_idem, space_homo]
      · rw [dite_eq_right hy, dite_eq_right hy, dite_eq_right hy]
        set ya := q(y₁, a, y₂)
        set yc := q(y₁, c, y₂)
        set α := prodAlpha hh x₁ y₁ x₂ y₂ hy
        set β := prodBeta hh x₁ y₁ x₂ y₂ hy
        by_cases hyac : ya = yc
        · rw [dite_eq_left hyac]
          have hya_eq : q(ya, b, yc) = ya := by
            rw [← hyac]
            exact space_idem ya b
          have hp_eq : q(y₁, p a b c, y₂) = ya := by
            rw [← space_homo y₁ y₂ a b c]
            exact hya_eq
          rw [hp_eq, ← hyac, space_idem]
        · rw [dite_eq_right hyac]
          have hu := prodAlpha_beta_unique hh hyac
            (u := α) (v := β) rfl rfl
          rw [← hu.1, ← hu.2, space_homo y₁ y₂ a b c]
    · exact space_homo y₁ y₂ a b c

end GeneralExample

section LinearExample

variable {A : Type*} [MobiAlgebra A]
variable {F : Type*} [Field F]
variable {X Y : Type*} [AddCommGroup X] [Module F X] [MobiSpace A X] [MobiSpace A Y]

local notation "q(" x ", " a ", " y ")" => MobiSpace.q (A := A) x a y

/-- Linear two-point map `h(α, y, β) = f(y) • α + g(y) • β - K(y)` for Proposition 6.2. -/
def linearTwoPointMap (f g : Y → F) (K : Y → X) (α : X) (y : Y) (β : X) : X :=
  f y • α + g y • β - K y

/-- Non-vanishing `2 × 2` determinant `f(y₁) g(y₂) ≠ g(y₁) f(y₂)` (`\label{system}`) implies
unique two-point solvability for `linearTwoPointMap f g K`. -/
theorem hasUniqueTwoPointSolve_linear {f g : Y → F}
    (hdet : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → f y₁ * g y₂ ≠ g y₁ * f y₂) (K : Y → X) :
    HasUniqueTwoPointSolve (linearTwoPointMap f g K) := by
  intro x₁ x₂ y₁ y₂ hy
  have hΔ : f y₁ * g y₂ - f y₂ * g y₁ ≠ 0 := by
    intro h0
    apply hdet y₁ y₂ hy
    linear_combination h0
  set Δ := f y₁ * g y₂ - f y₂ * g y₁
  let α₀ : X := Δ⁻¹ • (g y₂ • (x₁ + K y₁) - g y₁ • (x₂ + K y₂))
  let β₀ : X := Δ⁻¹ • (-(f y₂ • (x₁ + K y₁)) + f y₁ • (x₂ + K y₂))
  refine ⟨(α₀, β₀), ⟨?_, ?_⟩, ?_⟩
  · dsimp [linearTwoPointMap, α₀, β₀]
    have hcoeff1 : f y₁ * (Δ⁻¹ * g y₂) + g y₁ * (Δ⁻¹ * (-f y₂)) = 1 := by
      field_simp [hΔ]
      ring
    have hcoeff2 : f y₁ * (Δ⁻¹ * (-g y₁)) + g y₁ * (Δ⁻¹ * f y₁) = 0 := by
      field_simp [hΔ]
      ring
    calc
      f y₁ • (Δ⁻¹ • (g y₂ • (x₁ + K y₁) - g y₁ • (x₂ + K y₂))) +
          g y₁ • (Δ⁻¹ • (-(f y₂ • (x₁ + K y₁)) + f y₁ • (x₂ + K y₂))) - K y₁
        = (f y₁ * (Δ⁻¹ * g y₂) + g y₁ * (Δ⁻¹ * (-f y₂))) • (x₁ + K y₁) +
          (f y₁ * (Δ⁻¹ * (-g y₁)) + g y₁ * (Δ⁻¹ * f y₁)) • (x₂ + K y₂) - K y₁ := by
          simp only [smul_add, smul_sub, smul_neg, smul_smul]
          module
      _ = x₁ := by
          rw [hcoeff1, hcoeff2, one_smul, zero_smul, add_zero, add_sub_cancel_right]
  · dsimp [linearTwoPointMap, α₀, β₀]
    have hcoeff1 : f y₂ * (Δ⁻¹ * g y₂) + g y₂ * (Δ⁻¹ * (-f y₂)) = 0 := by
      field_simp [hΔ]
      ring
    have hcoeff2 : f y₂ * (Δ⁻¹ * (-g y₁)) + g y₂ * (Δ⁻¹ * f y₁) = 1 := by
      field_simp [hΔ]
      ring
    calc
      f y₂ • (Δ⁻¹ • (g y₂ • (x₁ + K y₁) - g y₁ • (x₂ + K y₂))) +
          g y₂ • (Δ⁻¹ • (-(f y₂ • (x₁ + K y₁)) + f y₁ • (x₂ + K y₂))) - K y₂
        = (f y₂ * (Δ⁻¹ * g y₂) + g y₂ * (Δ⁻¹ * (-f y₂))) • (x₁ + K y₁) +
          (f y₂ * (Δ⁻¹ * (-g y₁)) + g y₂ * (Δ⁻¹ * f y₁)) • (x₂ + K y₂) - K y₂ := by
          simp only [smul_add, smul_sub, smul_neg, smul_smul]
          module
      _ = x₂ := by
          rw [hcoeff1, hcoeff2, zero_smul, one_smul, zero_add, add_sub_cancel_right]
  · rintro ⟨α, β⟩ ⟨h1, h2⟩
    dsimp [linearTwoPointMap] at h1 h2
    have heq1 : f y₁ • α + g y₁ • β = x₁ + K y₁ := sub_eq_iff_eq_add.mp h1
    have heq2 : f y₂ • α + g y₂ • β = x₂ + K y₂ := sub_eq_iff_eq_add.mp h2
    apply Prod.ext
    · dsimp [α₀]
      have hcomb : g y₂ • (x₁ + K y₁) - g y₁ • (x₂ + K y₂) = Δ • α := by
        rw [← heq1, ← heq2]
        simp only [Δ, sub_smul, smul_add, smul_smul]
        module
      rw [hcomb, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
    · dsimp [β₀]
      have hcomb : -(f y₂ • (x₁ + K y₁)) + f y₁ • (x₂ + K y₂) = Δ • β := by
        rw [← heq1, ← heq2]
        simp only [Δ, sub_smul, smul_add, smul_smul]
        module
      rw [hcomb, smul_smul, inv_mul_cancel₀ hΔ, one_smul]

/-- Closed-form Cramer-rule expression for `prodChi` in Proposition 6.2
(`\label{Linear Example}`) when `y₁ ≠ y₂`. -/
theorem prodChi_linear_of_ne {f g : Y → F}
    (hdet : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → f y₁ * g y₂ ≠ g y₁ * f y₂) (K : Y → X)
    (x₁ : X) {y₁ : Y} (a : A) (x₂ : X) {y₂ : Y} (hy : y₁ ≠ y₂) :
    prodChi (hasUniqueTwoPointSolve_linear hdet K) x₁ y₁ a x₂ y₂ =
      (f (q(y₁, a, y₂)) / (f y₁ * g y₂ - f y₂ * g y₁)) •
          (g y₂ • (x₁ + K y₁) - g y₁ • (x₂ + K y₂)) -
        (g (q(y₁, a, y₂)) / (f y₁ * g y₂ - f y₂ * g y₁)) •
          (f y₂ • (x₁ + K y₁) - f y₁ • (x₂ + K y₂)) -
        K (q(y₁, a, y₂)) := by
  have hΔ : f y₁ * g y₂ - f y₂ * g y₁ ≠ 0 := by
    intro h0
    apply hdet y₁ y₂ hy
    linear_combination h0
  set Δ := f y₁ * g y₂ - f y₂ * g y₁
  let α₀ : X := Δ⁻¹ • (g y₂ • (x₁ + K y₁) - g y₁ • (x₂ + K y₂))
  let β₀ : X := Δ⁻¹ • (-(f y₂ • (x₁ + K y₁)) + f y₁ • (x₂ + K y₂))
  have hspec1 : linearTwoPointMap f g K α₀ y₁ β₀ = x₁ := by
    dsimp [linearTwoPointMap, α₀, β₀]
    have hc1 : f y₁ * (Δ⁻¹ * g y₂) + g y₁ * (Δ⁻¹ * (-f y₂)) = 1 := by
      field_simp [hΔ]
      ring
    have hc2 : f y₁ * (Δ⁻¹ * (-g y₁)) + g y₁ * (Δ⁻¹ * f y₁) = 0 := by
      field_simp [hΔ]
      ring
    calc
      f y₁ • (Δ⁻¹ • (g y₂ • (x₁ + K y₁) - g y₁ • (x₂ + K y₂))) +
          g y₁ • (Δ⁻¹ • (-(f y₂ • (x₁ + K y₁)) + f y₁ • (x₂ + K y₂))) - K y₁
        = (f y₁ * (Δ⁻¹ * g y₂) + g y₁ * (Δ⁻¹ * (-f y₂))) • (x₁ + K y₁) +
          (f y₁ * (Δ⁻¹ * (-g y₁)) + g y₁ * (Δ⁻¹ * f y₁)) • (x₂ + K y₂) - K y₁ := by
          simp only [smul_add, smul_sub, smul_neg, smul_smul]
          module
      _ = x₁ := by
          rw [hc1, hc2, one_smul, zero_smul, add_zero, add_sub_cancel_right]
  have hspec2 : linearTwoPointMap f g K α₀ y₂ β₀ = x₂ := by
    dsimp [linearTwoPointMap, α₀, β₀]
    have hc1 : f y₂ * (Δ⁻¹ * g y₂) + g y₂ * (Δ⁻¹ * (-f y₂)) = 0 := by
      field_simp [hΔ]
      ring
    have hc2 : f y₂ * (Δ⁻¹ * (-g y₁)) + g y₂ * (Δ⁻¹ * f y₁) = 1 := by
      field_simp [hΔ]
      ring
    calc
      f y₂ • (Δ⁻¹ • (g y₂ • (x₁ + K y₁) - g y₁ • (x₂ + K y₂))) +
          g y₂ • (Δ⁻¹ • (-(f y₂ • (x₁ + K y₁)) + f y₁ • (x₂ + K y₂))) - K y₂
        = (f y₂ * (Δ⁻¹ * g y₂) + g y₂ * (Δ⁻¹ * (-f y₂))) • (x₁ + K y₁) +
          (f y₂ * (Δ⁻¹ * (-g y₁)) + g y₂ * (Δ⁻¹ * f y₁)) • (x₂ + K y₂) - K y₂ := by
          simp only [smul_add, smul_sub, smul_neg, smul_smul]
          module
      _ = x₂ := by
          rw [hc1, hc2, zero_smul, one_smul, zero_add, add_sub_cancel_right]
  have hu := prodAlpha_beta_unique (hasUniqueTwoPointSolve_linear hdet K) hy
    (u := α₀) (v := β₀) hspec1 hspec2
  dsimp [prodChi]
  rw [dite_eq_right hy, ← hu.1, ← hu.2]
  dsimp [linearTwoPointMap, α₀, β₀]
  simp only [div_eq_mul_inv, mul_comm (f (q(y₁, a, y₂))), mul_comm (g (q(y₁, a, y₂))), smul_smul]
  module

/-- Proposition 6.2 (`\label{Linear Example}`): linear product mobi space structure on `X × Y`. -/
@[instance_reducible]
noncomputable def prodOfLinear {f g : Y → F}
    (hdet : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → f y₁ * g y₂ ≠ g y₁ * f y₂) (K : Y → X) :
    MobiSpace A (X × Y) :=
  prodOfUniqueSolve (hasUniqueTwoPointSolve_linear hdet K)

end LinearExample

section ExtraDim

/-- Theorem 3.2 (`\label{thm:extra dim}`, `\label{matrix3.2}`): given `f, g : ℝ → ℝ`, a convex
interval `I : Set ℝ` such that `f(s) g(t) ≠ f(t) g(s)` for all `s ≠ t` in `I`, a real vector
space `V`, and `K : I → V`, the product `V × I` is a `unitInterval`-mobi space. -/
@[instance_reducible]
noncomputable def extraDim (f g : ℝ → ℝ) {I : Set ℝ} (hI : Convex ℝ I)
    (hdet : ∀ s ∈ I, ∀ t ∈ I, t ≠ s → f s * g t ≠ f t * g s)
    (V : Type*) [AddCommGroup V] [Module ℝ V] (K : I → V) :
    MobiSpace unitInterval (V × I) :=
  let _ : MobiSpace unitInterval I := (affineMobiSpaceConvexSet hI).toMobiSpace
  prodOfLinear
    (f := fun s : I ↦ f s)
    (g := fun s : I ↦ g s)
    (fun s t hst ↦ by
      rw [mul_comm (g s) (f t)]
      exact hdet s s.2 t t.2 (Subtype.coe_ne_coe.mpr hst.symm))
    K

end ExtraDim

end MobiSpace

end Papers.arxiv_2102_02692

end
