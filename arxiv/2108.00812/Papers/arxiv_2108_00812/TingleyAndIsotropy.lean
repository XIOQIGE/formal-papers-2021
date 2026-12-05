module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, José Navarro
   Garmendia, "Isometries of ultrametric normed spaces", arXiv:2108.00812,
   https://arxiv.org/abs/2108.00812. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2108_00812.Fractality

import Mathlib.Analysis.Normed.Field.Ultra

/-!
# Isotropy and Tingley's Problem for Ultrametric Normed Spaces

This module formalizes Section 3.1 and the positive extension theory of Section 3.2 of Cabello
Sánchez and Navarro Garmendia (`arXiv:2108.00812v1`) under standard Lean axioms, applying the
fractal decomposition of ultrametric isometries from `Papers.arxiv-2108.00812.Fractality` to sphere
isotropy (Mazur's rotation problem in the ultrametric setting) and Tingley's isometric extension
problem. Companion counterexamples are formalized in
`Papers.arxiv-2108.00812.TingleyCounterexamples`.

## Main declarations

* `Papers.arxiv_2108_00812.exists_sphere_isometryEquiv_apply_eq`,
  `Papers.arxiv_2108_00812.exists_centered_isometryEquiv_apply_eq`: transitive action of sphere
  autoisometries on each sphere $S_X(r)$ and of centred global autoisometries between any two
  vectors of equal norm in an ultrametric normed group.
* `Papers.arxiv_2108_00812.isUltrametricDist_iff_bddAbove_range_natCast`,
  `Papers.arxiv_2108_00812.isUltrametricDist_field_of_normedSpace`: a normed division ring is
  ultrametric if and only if the image of $\mathbb{N}$ is bounded in norm, and any base field of a
  nontrivial ultrametric normed space is automatically ultrametric.
* `Papers.arxiv_2108_00812.centeredBallIsoOfSphereIso`: centred surjective open-ball isometry
  $B_X(0, r) \simeq_{\mathrm{iso}} B_Y(0, r)$ induced by conjugating a sphere isometry
  $\tau : S_X(r) \simeq_{\mathrm{iso}} S_Y(r)$ with translations.
* `Papers.arxiv_2108_00812.tingley_eq_radius_of_extends`,
  `Papers.arxiv_2108_00812.tingley_extension_of_eq_radius`,
  `Papers.arxiv_2108_00812.tingley_extends_iff_eq_radius`,
  `Papers.arxiv_2108_00812.tingley_centered_extends_iff_eq_radius`: for nonempty spheres of
  positive radii $r, r' > 0$ over a nontrivially normed field, a surjective sphere isometry
  $\tau : S_X(r) \to S_Y(r')$ extends to a global surjective isometry $X \to Y$ (and equivalently
  to a centred one) if and only if $r' = r$.
* `Papers.arxiv_2108_00812.tingley_of_diam_eq`,
  `Papers.arxiv_2108_00812.tingley_of_exists_unit_sub_norm_one`,
  `Papers.arxiv_2108_00812.tingley_of_norm_two_eq_one`,
  `Papers.arxiv_2108_00812.tingley_of_denselyNormedField`,
  `Papers.arxiv_2108_00812.tingley_of_nontrivial_quotient`,
  `Papers.arxiv_2108_00812.padicThreeSq_tingley_unitSphere_example`: automatic equality $r' = r$
  and centred global isometric extension whenever $\mathrm{diam}\, S_X(r) = r$ and
  $\mathrm{diam}\, S_Y(r') = r'$, instantiated on $\mathbb{Q}_3 \times \mathbb{Q}_3$.

## Source correspondence

* Section 3.1, Corollary 3.2 (lines 372–383): `exists_sphere_isometryEquiv_apply_eq`,
  `exists_centered_isometryEquiv_apply_eq`.
* Section 3.1, Remark 3.3 (lines 386–396, Schikhof 8.2):
  `isUltrametricDist_iff_bddAbove_range_natCast`, `isUltrametricDist_field_of_normedSpace`.
* Section 3.2, Proposition 3.4 (``, lines 427–451):
  `centeredBallIsoOfSphereIso`, `tingley_eq_radius_of_extends`, `tingley_extension_of_eq_radius`,
  `tingley_extends_iff_eq_radius`, `tingley_centered_extends_iff_eq_radius`, `tingley_of_diam_eq`,
  `tingley_of_exists_unit_sub_norm_one`, `tingley_of_norm_two_eq_one`,
  `tingley_of_denselyNormedField`, `tingley_of_nontrivial_quotient`.

## Formalization Notes

* In Section 3.2, Proposition 3.4 (``, lines 427–432 of `arXiv:2108.00812v1`), the
  statement asserts that for any nontrivially valued field $\mathbb{K}$ and any surjective isometry
  $\tau : S_X(r) \to S_Y(r')$ between nonempty spheres ($r, r' > 0$), one automatically has
  $r' = r$ and $\tau$ extends to a surjective isometry $\widetilde{\tau} : X \to Y$ (in lines
  435–450 the proof implicitly assumes $r' = r$). Here we prove that $r' = r$ is necessary and
  sufficient for global extendability (`tingley_extends_iff_eq_radius`) and holds automatically
  whenever $\mathrm{diam}\, S_X(r) = r$ and $\mathrm{diam}\, S_Y(r') = r'$ (for example when
  $|2| = 1$, when $\mathbb{K}$ is densely normed, or when both sphere open-ball quotients are
  nontrivial). The 2-adic Banach counterexample with $r = \frac{3}{2}$ and $r' = 1$ is formalized in
  `Papers.arxiv-2108.00812.TingleyCounterexamples`.
-/

public section

open Function Set

namespace Papers.arxiv_2108_00812

/-! ### Section 3.1: Isotropy of ultrametric spaces and boundedness of $\mathbb{N}$ -/

private def setCongrIsometryEquiv {X : Type*} [PseudoMetricSpace X] {A B : Set X} (h : A = B) :
    A ≃ᵢ B where
  toFun z := ⟨z.1, h ▸ z.2⟩
  invFun w := ⟨w.1, h.symm ▸ w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun _ _ := rfl

@[simp]
private theorem setCongrIsometryEquiv_coe {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    (h : A = B) (z : A) : (setCongrIsometryEquiv h z : X) = (z : X) :=
  rfl

private noncomputable def quotientBallTransBetween {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ} (hr : 0 < r) (q₁ q₂ : SphereBallQuotient X r hr)
    (a b : Metric.sphere (0 : X) r) (ha : (⟦a⟧ : SphereBallQuotient X r hr) = q₁)
    (hb : (⟦b⟧ : SphereBallQuotient X r hr) = q₂) :
    quotientBall hr q₁ ≃ᵢ quotientBall hr q₂ :=
  have h₁ : quotientBall hr q₁ = Metric.ball (a : X) r := by rw [← ha, quotientBall_mk]
  have h₂ : Metric.ball (b : X) r = quotientBall hr q₂ := by rw [← hb, quotientBall_mk]
  (setCongrIsometryEquiv h₁).trans <|
    (ballPointTranslationIsometry (Metric.mem_ball_self hr) (Metric.mem_ball_self hr)).trans
      (setCongrIsometryEquiv h₂)

@[simp]
private theorem quotientBallTransBetween_coe {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ} (hr : 0 < r) (q₁ q₂ : SphereBallQuotient X r hr)
    (a b : Metric.sphere (0 : X) r) (ha : (⟦a⟧ : SphereBallQuotient X r hr) = q₁)
    (hb : (⟦b⟧ : SphereBallQuotient X r hr) = q₂) (z : quotientBall hr q₁) :
    (quotientBallTransBetween hr q₁ q₂ a b ha hb z : X) = (z : X) + ((b : X) - (a : X)) := by
  dsimp only [quotientBallTransBetween]
  simp only [IsometryEquiv.trans_apply, setCongrIsometryEquiv_coe,
    ballPointTranslationIsometry_coe]

/-- On any sphere of positive radius `r > 0` in an ultrametric normed additive group, the group of
surjective sphere autoisometries acts transitively: for any `x, y ∈ S_X(r)`, there exists
`φ : S_X(r) ≃ᵢ S_X(r)` sending `x` to `y`. -/
theorem exists_sphere_isometryEquiv_apply_eq {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ} (hr : 0 < r) (x y : Metric.sphere (0 : X) r) :
    ∃ φ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : X) r, φ x = y := by
  classical
  let σ : Equiv.Perm (SphereBallQuotient X r hr) :=
    Equiv.swap (⟦x⟧ : SphereBallQuotient X r hr) ⟦y⟧
  let φ_balls : ∀ q : SphereBallQuotient X r hr,
      quotientBall hr q ≃ᵢ quotientBall hr (σ q) := fun q ↦
    if hq : q = ⟦x⟧ then
      quotientBallTransBetween hr q (σ q) x y hq.symm
        (by rw [hq]; exact (Equiv.swap_apply_left _ _).symm)
    else
      quotientBallTransBetween hr q (σ q) (Quotient.out q) (Quotient.out (σ q))
        (Quotient.out_eq q) (Quotient.out_eq (σ q))
  refine ⟨glueQuotientBallIsometries hr σ φ_balls, Subtype.ext ?_⟩
  rw [glueQuotientBallIsometries_coe]
  dsimp only [φ_balls]
  rw [dite_eq_left rfl, quotientBallTransBetween_coe]
  abel

/-- Isotropy of ultrametric normed spaces: for any two vectors `x, y` of equal norm in an
ultrametric normed additive group `X`, there exists a centred surjective autoisometry `f : X ≃ᵢ X`
(`f 0 = 0`) such that `f x = y`. -/
theorem exists_centered_isometryEquiv_apply_eq {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {x y : X} (hxy : ‖x‖ = ‖y‖) :
    ∃ f : X ≃ᵢ X, f 0 = 0 ∧ f x = y := by
  classical
  by_cases hx0 : x = 0
  · have hy0 : y = 0 := norm_eq_zero.mp (by simpa [hx0] using hxy.symm)
    exact ⟨IsometryEquiv.refl X, rfl, by rw [hx0, hy0]; rfl⟩
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_s : x ∈ Metric.sphere (0 : X) ‖x‖ := mem_sphere_zero_iff_norm.mpr rfl
    have hy_s : y ∈ Metric.sphere (0 : X) ‖x‖ := mem_sphere_zero_iff_norm.mpr hxy.symm
    obtain ⟨φ, hφ⟩ := exists_sphere_isometryEquiv_apply_eq hr ⟨x, hx_s⟩ ⟨y, hy_s⟩
    let F : ∀ r' : ℝ, 0 < r' → (Metric.sphere (0 : X) r' ≃ᵢ Metric.sphere (0 : X) r') :=
      fun r' _ ↦ if h : r' = ‖x‖ then h ▸ φ else IsometryEquiv.refl _
    refine ⟨glueGlobalSphereIsometries F, glueGlobalSphereIsometries_zero F, ?_⟩
    rw [glueGlobalSphereIsometries_of_mem_sphere F hr hx_s]
    dsimp only [F]
    rw [dite_eq_left rfl, hφ]

/-- A normed division ring `K` carries an ultrametric distance if and only if the image of the
natural numbers `ℕ → K` is bounded in norm. -/
theorem isUltrametricDist_iff_bddAbove_range_natCast (K : Type*) [NormedDivisionRing K] :
    IsUltrametricDist K ↔ BddAbove (Set.range fun n : ℕ ↦ ‖(n : K)‖) := by
  rw [isUltrametricDist_iff_forall_norm_natCast_le_one]
  refine ⟨fun h ↦ ⟨1, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact h n
  · rintro ⟨B, hB⟩ n
    by_contra! hn
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hn
    have hmem : ‖((n ^ k : ℕ) : K)‖ ≤ B := hB ⟨n ^ k, rfl⟩
    rw [Nat.cast_pow, norm_pow] at hmem
    linarith

/-- Any normed field `K` admitting a normed space `X` with an ultrametric norm and at least one
nonzero vector is itself automatically ultrametric. -/
theorem isUltrametricDist_field_of_normedSpace {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] (hne : ∃ x : X, x ≠ 0) :
    IsUltrametricDist K := by
  obtain ⟨x, hx⟩ := hne
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [isUltrametricDist_normedField_iff]
  intro a b
  have hsmul : ‖(a + b) • x‖ ≤ max ‖a • x‖ ‖b • x‖ := by
    rw [add_smul]
    exact IsUltrametricDist.norm_add_le_max (a • x) (b • x)
  rw [norm_smul, norm_smul, norm_smul, ← max_mul_of_nonneg _ _ hx_pos.le] at hsmul
  exact le_of_mul_le_mul_right hsmul hx_pos

/-! ### Section 3.2: Tingley's problem — equal-radius necessity and centred extension -/

private theorem radius_le_of_extends {X Y : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [NormedAddCommGroup Y] {r r' : ℝ} (hr' : 0 < r') (hne : (Metric.sphere (0 : X) r).Nonempty)
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r')
    (f : X ≃ᵢ Y) (hf : ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y)) :
    r ≤ r' := by
  by_contra! hlt
  let s₀ : Metric.sphere (0 : X) r := ⟨hne.some, hne.some_mem⟩
  have hx₀ : ‖(s₀ : X)‖ = r := mem_sphere_zero_iff_norm.mp s₀.2
  have hy₀ : ‖(τ s₀ : Y)‖ = r' := mem_sphere_zero_iff_norm.mp (τ s₀).2
  let z : X := f.symm 0
  have hfz : f z = 0 := f.apply_symm_apply 0
  have hz_dist : ‖z - (s₀ : X)‖ = r' := by
    rw [← isometry_iff_norm_sub.mp f.isometry (s₀ : X) z, hfz, hf s₀, zero_sub, norm_neg, hy₀]
  have hz_norm : ‖z‖ = r := by
    rw [← add_sub_cancel (s₀ : X) z, norm_add_eq_left_of_norm_lt (by linarith), hx₀]
  have hz_mem : z ∈ Metric.sphere (0 : X) r := mem_sphere_zero_iff_norm.mpr hz_norm
  have hr'0 : ‖(0 : Y)‖ = r' := by
    rw [← hfz, hf ⟨z, hz_mem⟩]
    exact mem_sphere_zero_iff_norm.mp (τ ⟨z, hz_mem⟩).2
  rw [norm_zero] at hr'0
  linarith

/-- Necessity of equal radii in the ultrametric Tingley problem: if `r, r' > 0`, `S_X(r)` is
nonempty, and a surjective sphere isometry `τ : S_X(r) ≃ᵢ S_Y(r')` extends to a global surjective
isometry `X ≃ᵢ Y`, then `r' = r`. -/
theorem tingley_eq_radius_of_extends {X Y : Type*} [NormedAddCommGroup X] [IsUltrametricDist X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hne : (Metric.sphere (0 : X) r).Nonempty)
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r')
    (hext : ∃ f : X ≃ᵢ Y, ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y)) :
    r' = r := by
  obtain ⟨f, hf⟩ := hext
  have hle : r ≤ r' := radius_le_of_extends hr' hne τ f hf
  let s₀ : Metric.sphere (0 : X) r := ⟨hne.some, hne.some_mem⟩
  have hneY : (Metric.sphere (0 : Y) r').Nonempty := ⟨(τ s₀ : Y), (τ s₀).2⟩
  have hsymm : ∀ t : Metric.sphere (0 : Y) r', f.symm (t : Y) = (τ.symm t : X) := fun t ↦ by
    apply f.injective
    rw [f.apply_symm_apply, hf (τ.symm t), τ.apply_symm_apply]
  exact le_antisymm (radius_le_of_extends hr hneY τ.symm f.symm hsymm) hle

/-- Given `x₀ ∈ S_X(r)` and a surjective sphere isometry `τ : S_X(r) ≃ᵢ S_Y(r)`, conjugation by
translations `z ↦ τ (z + x₀) - τ x₀` yields a centred surjective open-ball isometry
`B_X(0, r) ≃ᵢ B_Y(0, r)`. -/
noncomputable def centeredBallIsoOfSphereIso {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y] {r : ℝ}
    (x₀ : Metric.sphere (0 : X) r) (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r) :
    Metric.ball (0 : X) r ≃ᵢ Metric.ball (0 : Y) r :=
  have hx₀ : ‖(x₀ : X)‖ = r := mem_sphere_zero_iff_norm.mp x₀.2
  have hy₀ : ‖(τ x₀ : Y)‖ = r := mem_sphere_zero_iff_norm.mp (τ x₀).2
  have hX : ∀ z : Metric.ball (0 : X) r, (z : X) + (x₀ : X) ∈ Metric.sphere (0 : X) r := fun z ↦ by
    rw [mem_sphere_zero_iff_norm,
      norm_add_eq_right_of_norm_lt ((mem_ball_zero_iff.mp z.2).trans_eq hx₀.symm), hx₀]
  have hY : ∀ w : Metric.ball (0 : Y) r, (w : Y) + (τ x₀ : Y) ∈ Metric.sphere (0 : Y) r :=
    fun w ↦ by
      rw [mem_sphere_zero_iff_norm,
        norm_add_eq_right_of_norm_lt ((mem_ball_zero_iff.mp w.2).trans_eq hy₀.symm), hy₀]
  have htoY : ∀ z : Metric.ball (0 : X) r,
      (τ ⟨(z : X) + (x₀ : X), hX z⟩ : Y) - (τ x₀ : Y) ∈ Metric.ball (0 : Y) r := fun z ↦ by
    rw [mem_ball_zero_iff,
      isometry_subtype_iff_norm_sub.mp τ.isometry x₀ ⟨(z : X) + (x₀ : X), hX z⟩,
      add_sub_cancel_right]
    exact mem_ball_zero_iff.mp z.2
  have htoX : ∀ w : Metric.ball (0 : Y) r,
      (τ.symm ⟨(w : Y) + (τ x₀ : Y), hY w⟩ : X) - (x₀ : X) ∈ Metric.ball (0 : X) r := fun w ↦ by
    have hx₀_symm : (x₀ : X) = (τ.symm (τ x₀) : X) :=
      congr_arg Subtype.val (τ.symm_apply_apply x₀).symm
    rw [mem_ball_zero_iff, hx₀_symm,
      isometry_subtype_iff_norm_sub.mp τ.symm.isometry (τ x₀) ⟨(w : Y) + (τ x₀ : Y), hY w⟩,
      add_sub_cancel_right]
    exact mem_ball_zero_iff.mp w.2
  { toFun := fun z ↦ ⟨(τ ⟨(z : X) + (x₀ : X), hX z⟩ : Y) - (τ x₀ : Y), htoY z⟩
    invFun := fun w ↦ ⟨(τ.symm ⟨(w : Y) + (τ x₀ : Y), hY w⟩ : X) - (x₀ : X), htoX w⟩
    left_inv := fun z ↦ Subtype.ext <| by
      dsimp only
      have h1 : (⟨(τ ⟨(z : X) + (x₀ : X), hX z⟩ : Y) - (τ x₀ : Y) + (τ x₀ : Y),
          hY ⟨_, htoY z⟩⟩ : Metric.sphere (0 : Y) r) = τ ⟨(z : X) + (x₀ : X), hX z⟩ :=
        Subtype.ext (sub_add_cancel _ _)
      rw [h1, τ.symm_apply_apply, add_sub_cancel_right]
    right_inv := fun w ↦ Subtype.ext <| by
      dsimp only
      have h1 : (⟨(τ.symm ⟨(w : Y) + (τ x₀ : Y), hY w⟩ : X) - (x₀ : X) + (x₀ : X),
          hX ⟨_, htoX w⟩⟩ : Metric.sphere (0 : X) r) = τ.symm ⟨(w : Y) + (τ x₀ : Y), hY w⟩ :=
        Subtype.ext (sub_add_cancel _ _)
      rw [h1, τ.apply_symm_apply, add_sub_cancel_right]
    isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦ by
      dsimp only
      rw [sub_sub_sub_cancel_right, isometry_subtype_iff_norm_sub.mp τ.isometry
        ⟨(a : X) + (x₀ : X), hX a⟩ ⟨(b : X) + (x₀ : X), hX b⟩, add_sub_add_right_eq_sub] }

/-- The open-ball isometry `centeredBallIsoOfSphereIso` maps `0` to `0`. -/
@[simp]
theorem centeredBallIsoOfSphereIso_zero {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y] {r : ℝ} (hr : 0 < r)
    (x₀ : Metric.sphere (0 : X) r) (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r) :
    (centeredBallIsoOfSphereIso x₀ τ ⟨0, Metric.mem_ball_self hr⟩ : Y) = 0 := by
  change (τ ⟨(0 : X) + (x₀ : X), _⟩ : Y) - (τ x₀ : Y) = 0
  rw [show (⟨(0 : X) + (x₀ : X), _⟩ : Metric.sphere (0 : X) r) = x₀ from Subtype.ext (zero_add _),
    sub_self]

private noncomputable def smallSphereIsoOfSphereIso {X Y : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] [NormedAddCommGroup Y] [IsUltrametricDist Y] {r : ℝ} (hr : 0 < r)
    (x₀ : Metric.sphere (0 : X) r) (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r)
    {s : ℝ} (hs_lt : s < r) :
    Metric.sphere (0 : X) s ≃ᵢ Metric.sphere (0 : Y) s :=
  let φ := centeredBallIsoOfSphereIso x₀ τ
  have hnorm : ∀ u : Metric.ball (0 : X) r, ‖(φ u : Y)‖ = ‖(u : X)‖ := fun u ↦ by
    have h0 := centeredBallIsoOfSphereIso_zero hr x₀ τ
    calc ‖(φ u : Y)‖ = ‖(φ u : Y) - (φ ⟨0, Metric.mem_ball_self hr⟩ : Y)‖ := by rw [h0, sub_zero]
      _ = ‖(u : X) - 0‖ := isometry_subtype_iff_norm_sub.mp φ.isometry _ u
      _ = ‖(u : X)‖ := congr_arg norm (sub_zero _)
  have hmemX : ∀ z : Metric.sphere (0 : X) s, (z : X) ∈ Metric.ball (0 : X) r := fun z ↦
    mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp z.2).trans_lt hs_lt)
  have hmemY : ∀ w : Metric.sphere (0 : Y) s, (w : Y) ∈ Metric.ball (0 : Y) r := fun w ↦
    mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp w.2).trans_lt hs_lt)
  { toFun := fun z ↦ ⟨(φ ⟨z.1, hmemX z⟩ : Y),
      mem_sphere_zero_iff_norm.mpr ((hnorm _).trans (mem_sphere_zero_iff_norm.mp z.2))⟩
    invFun := fun w ↦ ⟨(φ.symm ⟨w.1, hmemY w⟩ : X), mem_sphere_zero_iff_norm.mpr <| by
      rw [← hnorm (φ.symm ⟨w.1, hmemY w⟩), φ.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp w.2⟩
    left_inv := fun z ↦ Subtype.ext <| by
      dsimp only
      have heq : (⟨(φ ⟨z.1, hmemX z⟩ : Y), _⟩ : Metric.ball (0 : Y) r) = φ ⟨z.1, hmemX z⟩ :=
        Subtype.ext rfl
      rw [heq, φ.symm_apply_apply]
    right_inv := fun w ↦ Subtype.ext <| by
      dsimp only
      have heq : (⟨(φ.symm ⟨w.1, hmemY w⟩ : X), _⟩ : Metric.ball (0 : X) r) =
          φ.symm ⟨w.1, hmemY w⟩ := Subtype.ext rfl
      rw [heq, φ.apply_symm_apply]
    isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦
      isometry_subtype_iff_norm_sub.mp φ.isometry ⟨a.1, hmemX a⟩ ⟨b.1, hmemX b⟩ }

private noncomputable def scaleSphereIsometryBetween {K X Y : Type*} [NormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
    {c : K} (hc : c ≠ 0) {s t : ℝ} (ht : ‖c‖ * s = t)
    (e : Metric.sphere (0 : X) s ≃ᵢ Metric.sphere (0 : Y) s) :
    Metric.sphere (0 : X) t ≃ᵢ Metric.sphere (0 : Y) t :=
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hunscaleX : ∀ x : Metric.sphere (0 : X) t, c⁻¹ • (x : X) ∈ Metric.sphere (0 : X) s :=
    fun x ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, mem_sphere_zero_iff_norm.mp x.2, ← ht,
        inv_mul_cancel_left₀ hcn]
  have hunscaleY : ∀ y : Metric.sphere (0 : Y) t, c⁻¹ • (y : Y) ∈ Metric.sphere (0 : Y) s :=
    fun y ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, mem_sphere_zero_iff_norm.mp y.2, ← ht,
        inv_mul_cancel_left₀ hcn]
  have hscaleY : ∀ y : Metric.sphere (0 : Y) s, c • (y : Y) ∈ Metric.sphere (0 : Y) t :=
    fun y ↦ by rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp y.2, ht]
  have hscaleX : ∀ x : Metric.sphere (0 : X) s, c • (x : X) ∈ Metric.sphere (0 : X) t :=
    fun x ↦ by rw [mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.mp x.2, ht]
  { toFun := fun x ↦ ⟨c • (e ⟨c⁻¹ • (x : X), hunscaleX x⟩ : Y), hscaleY _⟩
    invFun := fun y ↦ ⟨c • (e.symm ⟨c⁻¹ • (y : Y), hunscaleY y⟩ : X), hscaleX _⟩
    left_inv := fun x ↦ Subtype.ext <| by
      dsimp only
      have h1 : (⟨c⁻¹ • (c • (e ⟨c⁻¹ • (x : X), hunscaleX x⟩ : Y)),
          hunscaleY ⟨_, hscaleY _⟩⟩ : Metric.sphere (0 : Y) s) =
          e ⟨c⁻¹ • (x : X), hunscaleX x⟩ := Subtype.ext (inv_smul_smul₀ hc _)
      rw [h1, e.symm_apply_apply, smul_inv_smul₀ hc]
    right_inv := fun y ↦ Subtype.ext <| by
      dsimp only
      have h1 : (⟨c⁻¹ • (c • (e.symm ⟨c⁻¹ • (y : Y), hunscaleY y⟩ : X)),
          hunscaleX ⟨_, hscaleX _⟩⟩ : Metric.sphere (0 : X) s) =
          e.symm ⟨c⁻¹ • (y : Y), hunscaleY y⟩ := Subtype.ext (inv_smul_smul₀ hc _)
      rw [h1, e.apply_symm_apply, smul_inv_smul₀ hc]
    isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦ by
      dsimp only
      rw [← smul_sub, norm_smul, isometry_subtype_iff_norm_sub.mp e.isometry _ _,
        ← smul_sub, norm_smul, norm_inv, ← mul_assoc, mul_inv_cancel₀ hcn, one_mul] }

/-- Equal-radius Tingley extension theorem for ultrametric normed spaces: over a nontrivially
normed field `K`, any surjective isometry `τ : S_X(r) ≃ᵢ S_Y(r)` between nonempty spheres of the
same positive radius `r > 0` extends to a centred surjective isometry `f : X ≃ᵢ Y` (`f 0 = 0`). -/
theorem tingley_extension_of_eq_radius {K X Y : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]
    {r : ℝ} (hr : 0 < r) (hne : (Metric.sphere (0 : X) r).Nonempty)
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r) :
    ∃ f : X ≃ᵢ Y, f 0 = 0 ∧ ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y) := by
  classical
  let x₀ : Metric.sphere (0 : X) r := ⟨hne.some, hne.some_mem⟩
  obtain ⟨α, hα⟩ := NormedField.exists_one_lt_norm K
  have hα_pos : 0 < ‖α‖ := zero_lt_one.trans hα
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp hα_pos.ne'
  let leIso : ∀ {s : ℝ}, s ≤ r → (Metric.sphere (0 : X) s ≃ᵢ Metric.sphere (0 : Y) s) :=
    fun {s} hs_le ↦
      if hs_eq : s = r then hs_eq ▸ τ
      else smallSphereIsoOfSphereIso hr x₀ τ (lt_of_le_of_ne hs_le hs_eq)
  have hex_pow : ∀ t : ℝ, ∃ n : ℕ, t ≤ r * ‖α‖ ^ n := fun t ↦ by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / r) hα
    exact ⟨n, by linarith [(div_lt_iff₀ hr).mp hn]⟩
  let F : ∀ t : ℝ, 0 < t → (Metric.sphere (0 : X) t ≃ᵢ Metric.sphere (0 : Y) t) :=
    fun t _ ↦
      if ht_le : t ≤ r then leIso ht_le
      else
        let n : ℕ := Classical.choose (hex_pow t)
        have hn : t ≤ r * ‖α‖ ^ n := Classical.choose_spec (hex_pow t)
        have hpow_pos : 0 < ‖α‖ ^ n := pow_pos hα_pos n
        have hs_le : t / ‖α‖ ^ n ≤ r := (div_le_iff₀ hpow_pos).mpr hn
        have hmul : ‖α ^ n‖ * (t / ‖α‖ ^ n) = t := by
          rw [norm_pow, mul_div_cancel₀ _ hpow_pos.ne']
        scaleSphereIsometryBetween (pow_ne_zero n hα_ne) hmul (leIso hs_le)
  refine ⟨glueGlobalSphereIsometriesBetween F, glueGlobalSphereIsometriesBetween_zero F, fun s ↦ ?_⟩
  rw [glueGlobalSphereIsometriesBetween_sphere_coe F hr s]
  dsimp only [F, leIso]
  rw [dite_eq_left le_rfl, dite_eq_left rfl]

/-- Necessary and sufficient criterion for the ultrametric Tingley problem over a nontrivially
normed field: for `r, r' > 0` and nonempty `S_X(r)`, a surjective sphere isometry
`τ : S_X(r) ≃ᵢ S_Y(r')` extends to a global surjective isometry `X ≃ᵢ Y` if and only if `r' = r`. -/
theorem tingley_extends_iff_eq_radius {K X Y : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hne : (Metric.sphere (0 : X) r).Nonempty)
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r') :
    (∃ f : X ≃ᵢ Y, ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y)) ↔ r' = r := by
  refine ⟨tingley_eq_radius_of_extends hr hr' hne τ, ?_⟩
  rintro rfl
  obtain ⟨f, _, hf⟩ := tingley_extension_of_eq_radius (K := K) hr hne τ
  exact ⟨f, hf⟩

/-- Centred equivalence for the ultrametric Tingley problem: over a nontrivially normed field,
`τ : S_X(r) ≃ᵢ S_Y(r')` (`r, r' > 0`, `S_X(r)` nonempty) extends to a centred surjective isometry
`f : X ≃ᵢ Y` (`f 0 = 0`) if and only if `r' = r`. -/
theorem tingley_centered_extends_iff_eq_radius {K X Y : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hne : (Metric.sphere (0 : X) r).Nonempty)
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r') :
    (∃ f : X ≃ᵢ Y, f 0 = 0 ∧ ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y)) ↔ r' = r := by
  refine ⟨fun ⟨f, _, hf⟩ ↦ tingley_eq_radius_of_extends hr hr' hne τ ⟨f, hf⟩, ?_⟩
  rintro rfl
  exact tingley_extension_of_eq_radius (K := K) hr hne τ

/-! ### Section 3.2: Sphere-diameter invariance and automatic `r' = r` criteria -/

private theorem diam_eq_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A : Set X} {B : Set Y} (τ : A ≃ᵢ B) : Metric.diam A = Metric.diam B := by
  rw [← Subtype.range_coe (s := A), isometry_subtype_coe.diam_range, τ.diam_univ,
    ← isometry_subtype_coe.diam_range, Subtype.range_coe]

/-- In any ultrametric normed additive group, the metric diameter of `S_X(r)` (`r ≥ 0`) is at most
its radius `r`. -/
theorem diam_sphere_le {X : Type*} [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℝ}
    (hr : 0 ≤ r) : Metric.diam (Metric.sphere (0 : X) r) ≤ r := by
  refine Metric.diam_le_of_forall_dist_le hr fun x hx y hy ↦ ?_
  rw [dist_eq_norm, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans_eq <| by
    rw [norm_neg, mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hy, max_self]

/-- Automatic radius equality and centred extension when both spheres attain their maximal
ultrametric diameter (`diam S_X(r) = r` and `diam S_Y(r') = r'`). -/
theorem tingley_of_diam_eq {K X Y : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]
    {r r' : ℝ} (hr : 0 < r) (hne : (Metric.sphere (0 : X) r).Nonempty)
    (hdX : Metric.diam (Metric.sphere (0 : X) r) = r)
    (hdY : Metric.diam (Metric.sphere (0 : Y) r') = r')
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r') :
    r' = r ∧ ∃ f : X ≃ᵢ Y, f 0 = 0 ∧ ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y) := by
  have hrr' : r' = r := by rw [← hdY, ← diam_eq_of_isometryEquiv τ, hdX]
  subst hrr'
  exact ⟨rfl, tingley_extension_of_eq_radius (K := K) hr hne τ⟩

/-- If `K` contains a norm-one scalar `μ` with `‖μ - 1‖ = 1`, then every nonempty sphere `S_X(r)`
(`r > 0`) in an ultrametric normed space over `K` has metric diameter equal to `r`. -/
theorem diam_sphere_eq_of_exists_unit_sub_norm_one {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] {r : ℝ} (hr : 0 < r)
    (hne : (Metric.sphere (0 : X) r).Nonempty) (hμ : ∃ μ : K, ‖μ‖ = 1 ∧ ‖μ - 1‖ = 1) :
    Metric.diam (Metric.sphere (0 : X) r) = r := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨μ, hμ1, hμsub⟩ := hμ
  have hx₀_norm : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  have hμx₀ : μ • x₀ ∈ Metric.sphere (0 : X) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hμ1, one_mul, hx₀_norm]
  have hdist : dist (μ • x₀) x₀ = r := by
    rw [dist_eq_norm, show μ • x₀ - x₀ = (μ - 1) • x₀ by rw [sub_smul, one_smul],
      norm_smul, hμsub, one_mul, hx₀_norm]
  exact le_antisymm (diam_sphere_le hr.le)
    (hdist.symm.trans_le (Metric.dist_le_diam_of_mem Metric.isBounded_sphere hμx₀ hx₀))

/-- Sufficient scalar condition for automatic `r' = r` and centred Tingley extension: there exists
`μ : K` with `‖μ‖ = 1` and `‖μ - 1‖ = 1` (equivalently, the residue field of `K` has more than two
elements). -/
theorem tingley_of_exists_unit_sub_norm_one {K X Y : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hne : (Metric.sphere (0 : X) r).Nonempty)
    (hμ : ∃ μ : K, ‖μ‖ = 1 ∧ ‖μ - 1‖ = 1)
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r') :
    r' = r ∧ ∃ f : X ≃ᵢ Y, f 0 = 0 ∧ ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y) := by
  let s₀ : Metric.sphere (0 : X) r := ⟨hne.some, hne.some_mem⟩
  have hneY : (Metric.sphere (0 : Y) r').Nonempty := ⟨(τ s₀ : Y), (τ s₀).2⟩
  exact tingley_of_diam_eq (K := K) hr hne
    (diam_sphere_eq_of_exists_unit_sub_norm_one hr hne hμ)
    (diam_sphere_eq_of_exists_unit_sub_norm_one hr' hneY hμ) τ

/-- Whenever `‖(2 : K)‖ = 1`, every nonempty sphere `S_X(r)` (`r > 0`) in an ultrametric normed
space over `K` has metric diameter `r` (realized by antipodal points `x₀` and `-x₀`). -/
theorem diam_sphere_eq_of_norm_two_eq_one {K X : Type*} [NormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] {r : ℝ} (hr : 0 < r)
    (hne : (Metric.sphere (0 : X) r).Nonempty) (h2 : ‖(2 : K)‖ = 1) :
    Metric.diam (Metric.sphere (0 : X) r) = r :=
  diam_sphere_eq_of_exists_unit_sub_norm_one (K := K) hr hne
    ⟨(-1 : K), by simp, by rw [show (-1 : K) - 1 = -(2 : K) by ring, norm_neg, h2]⟩

/-- Whenever `‖(2 : K)‖ = 1` (e.g. `ℚ_[p]` for any odd prime `p`), every surjective sphere isometry
`τ : S_X(r) ≃ᵢ S_Y(r')` (`r, r' > 0`, `S_X(r)` nonempty) forces `r' = r` and extends to a centred
surjective isometry `X ≃ᵢ Y`. -/
theorem tingley_of_norm_two_eq_one {K X Y : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hne : (Metric.sphere (0 : X) r).Nonempty)
    (h2 : ‖(2 : K)‖ = 1)
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r') :
    r' = r ∧ ∃ f : X ≃ᵢ Y, f 0 = 0 ∧ ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y) :=
  tingley_of_exists_unit_sub_norm_one (K := K) hr hr' hne
    ⟨(-1 : K), by simp, by rw [show (-1 : K) - 1 = -(2 : K) by ring, norm_neg, h2]⟩ τ

/-- Over a densely normed field `K`, every nonempty sphere `S_X(r)` (`r > 0`) in an ultrametric
normed space `X` has metric diameter `r`. -/
theorem diam_sphere_eq_of_denselyNormedField {K X : Type*} [DenselyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] {r : ℝ} (hr : 0 < r)
    (hne : (Metric.sphere (0 : X) r).Nonempty) :
    Metric.diam (Metric.sphere (0 : X) r) = r := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_norm : ‖x₀‖ = r := mem_sphere_zero_iff_norm.mp hx₀
  refine le_antisymm (diam_sphere_le hr.le) (le_of_forall_lt fun c hc ↦ ?_)
  rcases lt_or_ge c 0 with hc_neg | hc_nonneg
  · exact hc_neg.trans_le Metric.diam_nonneg
  · obtain ⟨a, ha_gt, ha_lt⟩ :=
      DenselyNormedField.lt_norm_lt (α := K) (c / r) 1
        (div_nonneg hc_nonneg hr.le) ((div_lt_one hr).mpr hc)
    have hax₀_lt : ‖a • x₀‖ < ‖x₀‖ := by
      rw [norm_smul, hx₀_norm]
      exact mul_lt_of_lt_one_left hr ha_lt
    have hx₁_mem : x₀ + a • x₀ ∈ Metric.sphere (0 : X) r := by
      rw [mem_sphere_zero_iff_norm, norm_add_eq_left_of_norm_lt hax₀_lt, hx₀_norm]
    have hdist_gt : c < dist (x₀ + a • x₀) x₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hx₀_norm]
      exact (div_lt_iff₀ hr).mp ha_gt
    exact hdist_gt.trans_le (Metric.dist_le_diam_of_mem Metric.isBounded_sphere hx₁_mem hx₀)

/-- Over a densely normed field `K` (such as `ℂ_p`), every surjective sphere isometry
`τ : S_X(r) ≃ᵢ S_Y(r')` (`r, r' > 0`, `S_X(r)` nonempty) between ultrametric normed spaces forces
`r' = r` and extends to a centred surjective isometry `X ≃ᵢ Y`. -/
theorem tingley_of_denselyNormedField {K X Y : Type*} [DenselyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hne : (Metric.sphere (0 : X) r).Nonempty)
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r') :
    r' = r ∧ ∃ f : X ≃ᵢ Y, f 0 = 0 ∧ ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y) := by
  let s₀ : Metric.sphere (0 : X) r := ⟨hne.some, hne.some_mem⟩
  have hneY : (Metric.sphere (0 : Y) r').Nonempty := ⟨(τ s₀ : Y), (τ s₀).2⟩
  exact tingley_of_diam_eq (K := K) hr hne
    (diam_sphere_eq_of_denselyNormedField (K := K) hr hne)
    (diam_sphere_eq_of_denselyNormedField (K := K) hr' hneY) τ

/-- Whenever the sphere open-ball quotient `S_X(r) / ~_r` (`r > 0`) has at least two distinct
classes, `S_X(r)` has metric diameter `r`. -/
theorem diam_sphere_eq_of_nontrivial_quotient {X : Type*} [NormedAddCommGroup X]
    [IsUltrametricDist X] {r : ℝ} (hr : 0 < r) (hX : Nontrivial (SphereBallQuotient X r hr)) :
    Metric.diam (Metric.sphere (0 : X) r) = r := by
  obtain ⟨q₁, q₂, hne_q⟩ := hX
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  have hdist : dist (x₂ : X) (x₁ : X) = r := by
    rw [dist_eq_norm]
    exact norm_sub_eq_of_sphereBallQuotient_ne hr hne_q
  exact le_antisymm (diam_sphere_le hr.le)
    (hdist.symm.trans_le (Metric.dist_le_diam_of_mem Metric.isBounded_sphere x₂.2 x₁.2))

/-- When both sphere open-ball quotients `S_X(r) / ~_r` and `S_Y(r') / ~_{r'}` are nontrivial,
every surjective sphere isometry `τ : S_X(r) ≃ᵢ S_Y(r')` over a nontrivially normed field forces
`r' = r` and extends to a centred surjective isometry `X ≃ᵢ Y`. -/
theorem tingley_of_nontrivial_quotient {K X Y : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y]
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hX : Nontrivial (SphereBallQuotient X r hr))
    (hY : Nontrivial (SphereBallQuotient Y r' hr'))
    (τ : Metric.sphere (0 : X) r ≃ᵢ Metric.sphere (0 : Y) r') :
    r' = r ∧ ∃ f : X ≃ᵢ Y, f 0 = 0 ∧ ∀ s : Metric.sphere (0 : X) r, f (s : X) = (τ s : Y) := by
  have ⟨q₁, _, _⟩ := hX
  obtain ⟨x₁, _⟩ := Quotient.exists_rep q₁
  exact tingley_of_diam_eq (K := K) hr ⟨(x₁ : X), x₁.2⟩
    (diam_sphere_eq_of_nontrivial_quotient hr hX)
    (diam_sphere_eq_of_nontrivial_quotient hr' hY) τ

/-- Concrete instantiation on `ℚ_[3] × ℚ_[3]`: `‖(2 : ℚ_[3])‖ = 1`, the unit sphere is nonempty,
and an explicit coordinate-swap autoisometry of the unit sphere extends to a centred global
autoisometry via `tingley_of_norm_two_eq_one`. -/
theorem padicThreeSq_tingley_unitSphere_example :
    ∃ τ : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1,
      τ ≠ IsometryEquiv.refl _ ∧
      ∃ f : (ℚ_[3] × ℚ_[3]) ≃ᵢ (ℚ_[3] × ℚ_[3]),
        f 0 = 0 ∧ ∀ s : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1, f (s : ℚ_[3] × ℚ_[3]) = (τ s : _) := by
  have h2 : ‖(2 : ℚ_[3])‖ = 1 := by
    simpa using (Padic.norm_intCast_eq_one_iff (p := 3) (z := 2)).mpr (by decide)
  have hswap_mem : ∀ s : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1,
      ((s : ℚ_[3] × ℚ_[3]).swap) ∈ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 := fun s ↦ by
    rw [mem_sphere_zero_iff_norm, Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm,
      ← Prod.norm_def, mem_sphere_zero_iff_norm.mp s.2]
  let τ : Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 ≃ᵢ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 :=
    { toFun := fun s ↦ ⟨(s : ℚ_[3] × ℚ_[3]).swap, hswap_mem s⟩
      invFun := fun s ↦ ⟨(s : ℚ_[3] × ℚ_[3]).swap, hswap_mem s⟩
      left_inv := fun s ↦ Subtype.ext (Prod.swap_swap (s : ℚ_[3] × ℚ_[3]))
      right_inv := fun s ↦ Subtype.ext (Prod.swap_swap (s : ℚ_[3] × ℚ_[3]))
      isometry_toFun := isometry_subtype_iff_norm_sub.mpr fun a b ↦ by
        simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap,
          max_comm] }
  have h10_mem : ((1 : ℚ_[3]), (0 : ℚ_[3])) ∈ Metric.sphere (0 : ℚ_[3] × ℚ_[3]) 1 := by
    simp [Prod.norm_def]
  have hτ_ne : τ ≠ IsometryEquiv.refl _ := fun h ↦ by
    have heq := congr_arg (fun e ↦ (e ⟨(1, 0), h10_mem⟩ : ℚ_[3] × ℚ_[3]).1) h
    exact one_ne_zero heq.symm
  obtain ⟨_, f, hf0, hf⟩ :=
    tingley_of_norm_two_eq_one one_pos one_pos ⟨(1, 0), h10_mem⟩ h2 τ
  exact ⟨τ, hτ_ne, f, hf0, hf⟩


end Papers.arxiv_2108_00812
