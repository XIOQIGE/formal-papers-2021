module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "The generalized Ermakov conservative system: A discussion", arXiv:2109.06276 (v1),
   https://arxiv.org/abs/2109.06276, DOI: https://doi.org/10.1140/epjp/s13360-021-01946-3.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2109_06276.GeneralizedErmakov
public import Papers.arxiv_2109_06276.PointNoether

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Euclidean Homothetic Algebra and Homothetic First Integrals of the Conservative Ermakov System

Formalization of the converse conservative potential characterization of Section 3 (`main.tex`,
lines 177–183), the 2d Euclidean homothetic Lie algebra (`main.tex`, lines 280–289), Subsection 4.1
(`\partial_T`, `\label{eq.PNerm1}`, lines 293–301), and Subsection 4.2 (`X \partial_X + Y
\partial_Y`, `\label{sec.erm.HV}`, `\label{eq.PNerm2a}`–`\label{eq.PNerm3c}`, lines 303–344) of
Antonios Mitsopoulos and Michael Tsamparlis, *"The generalized Ermakov conservative system: A
discussion"*, `arXiv:2109.06276v1`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_06276.ermakovPositiveQuadrant`,
  `Papers.arxiv_2109_06276.ermakovOpenDomain`,
  `Papers.arxiv_2109_06276.conservativeErmakovProfile`,
  `Papers.arxiv_2109_06276.eq_ermakovPotential_add_const_of_conservative`: exhaustiveness of
  `V(X, Y) = N(Y / X) / X ^ 2 + c₀` among conservative 2d autonomous Ermakov potentials.
* `Papers.arxiv_2109_06276.euclidTransX`, `Papers.arxiv_2109_06276.euclidTransY`,
  `Papers.arxiv_2109_06276.euclidRot`, `Papers.arxiv_2109_06276.euclidRadialHV`,
  `Papers.arxiv_2109_06276.euclidRadialPotential`,
  `Papers.arxiv_2109_06276.not_exists_mgradient_euclidRot`,
  `Papers.arxiv_2109_06276.linearIndependent_euclidHomotheticBasis`,
  `Papers.arxiv_2109_06276.isKillingField_euclideanPlane_iff`,
  `Papers.arxiv_2109_06276.isHomotheticFieldWith_euclideanPlane_iff`,
  `Papers.arxiv_2109_06276.isHomotheticField_euclideanPlane_iff`: generators and complete
  classification of the 4d homothetic Lie algebra of `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2109_06276.riemannianHamiltonian_ermakovPotential`,
  `Papers.arxiv_2109_06276.isPointNoetherSymmetryOn_ermakov_case1`,
  `Papers.arxiv_2109_06276.hasDerivAt_ermakovHamiltonian_of_pointNoether`: Subsection 4.1
  time-translation Noether symmetry `\partial_T` and Hamiltonian conservation.
* `Papers.arxiv_2109_06276.inner_euclidRadialHV_mgradient_ermakovPotential`,
  `Papers.arxiv_2109_06276.ermakovI2`, `Papers.arxiv_2109_06276.ermakovTripleFI`,
  `Papers.arxiv_2109_06276.det_fderiv_ermakovTripleFI_minor`,
  `Papers.arxiv_2109_06276.surjective_fderiv_ermakovTripleFI`,
  `Papers.arxiv_2109_06276.linearIndependent_fderiv_ermakovTripleFI`,
  `Papers.arxiv_2109_06276.exists_surjective_fderiv_ermakovTripleFI`: Subsection 4.2 Case 2
  symmetry `2 T \partial_T + X \partial_X + Y \partial_Y`, conservation of `I₂`, and
  superintegrability (functional independence of `I₀, H, I₂`).
* `Papers.arxiv_2109_06276.ermakovI3`,
  `Papers.arxiv_2109_06276.isPointNoetherSymmetryOn_ermakov_case3`,
  `Papers.arxiv_2109_06276.four_mul_ermakovHamiltonian_mul_ermakovI3`,
  `Papers.arxiv_2109_06276.ermakovI3_eq_div`,
  `Papers.arxiv_2109_06276.govinderLeach_syzygy`: Subsection 4.2 Case 3 symmetry, conservation
  of `I₃`, algebraic syzygy `I₃ = (I₂ ^ 2 + 2 I₀) / (4 H)`, and Govinder–Leach (1994) comparison.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_06276

open Bundle CovariantDerivative Filter Metric Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

/-! ### Private Euclidean Plane and Calculus Helpers -/

private lemma ext_plane {p r : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = r 0) (h1 : p 1 = r 1) :
    p = r := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ w ∈ Icc a b, HasDerivAt f 0 w) : f a = f b := by
  have hcont : ContinuousOn f (Icc a b) := fun w hw ↦ (hf w hw).continuousAt.continuousWithinAt
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hab hcont
    fun w hw ↦ hf w (Ioo_subset_Icc_self hw)
  linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')]

private lemma eq_of_hasDerivAt_zero_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {f : ℝ → ℝ} (hf : ∀ w ∈ J, HasDerivAt f 0 w) {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    f t = f t₀ := by
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact eq_of_hasDerivAt_zero_Icc hlt fun w hw ↦ hf w (hJ.out ht ht₀ hw)
  · rfl
  · exact (eq_of_hasDerivAt_zero_Icc hgt fun w hw ↦ hf w (hJ.out ht₀ ht hw)).symm

private lemma hasDerivAt_plane_vec {x y : ℝ → ℝ} {dx dy s : ℝ}
    (hx : HasDerivAt x dx s) (hy : HasDerivAt y dy s) :
    HasDerivAt (fun r ↦ !₂[x r, y r]) !₂[dx, dy] s := by
  have hlin : (fun r ↦ !₂[x r, y r]) = fun r ↦
      x r • EuclideanSpace.single 0 (1 : ℝ) + y r • EuclideanSpace.single 1 (1 : ℝ) := by
    ext r i; fin_cases i <;> simp
  rw [hlin]
  refine ((hx.smul_const _).add (hy.smul_const _)).congr_deriv ?_
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_coord {q : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hq : DifferentiableAt ℝ q T) (i : Fin 2) :
    HasDerivAt (fun s ↦ q s i) (deriv q T i) T :=
  (@EuclideanSpace.proj (Fin 2) ℝ _ i).hasFDerivAt.comp_hasDerivAt T hq.hasDerivAt

private lemma hasDerivAt_comp_plane {V : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ → ℝ}
    {dx dy s : ℝ} (hV : DifferentiableAt ℝ V !₂[x s, y s])
    (hx : HasDerivAt x dx s) (hy : HasDerivAt y dy s) :
    HasDerivAt (fun r ↦ V !₂[x r, y r])
      (gradient V !₂[x s, y s] 0 * dx + gradient V !₂[x s, y s] 1 * dy) s := by
  refine (hV.hasGradientAt.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_plane_vec hx hy)).congr_deriv
    ?_
  rw [InnerProductSpace.toDual_apply_apply, inner_euclideanPlane]; rfl

/-! ### 1. Converse Characterization of Conservative 2d Ermakov Potentials -/

/-- The open positive quadrant `{q | 0 < q 0 ∧ 0 < q 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
def ermakovPositiveQuadrant : Set (EuclideanSpace ℝ (Fin 2)) := {q | 0 < q 0 ∧ 0 < q 1}

/-- Unapplied definitional unfolding of `ermakovPositiveQuadrant`. -/
theorem ermakovPositiveQuadrant_def :
    ermakovPositiveQuadrant = {q : EuclideanSpace ℝ (Fin 2) | 0 < q 0 ∧ 0 < q 1} := by rfl

/-- Membership characterization for `ermakovPositiveQuadrant`. -/
@[simp, grind =]
theorem mem_ermakovPositiveQuadrant {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ ermakovPositiveQuadrant ↔ 0 < q 0 ∧ 0 < q 1 := by rfl

/-- Openness of `ermakovPositiveQuadrant`. -/
theorem isOpen_ermakovPositiveQuadrant : IsOpen ermakovPositiveQuadrant := by
  rw [ermakovPositiveQuadrant_def]
  exact (isOpen_lt continuous_const (@EuclideanSpace.proj (Fin 2) ℝ _ 0).continuous).inter
    (isOpen_lt continuous_const (@EuclideanSpace.proj (Fin 2) ℝ _ 1).continuous)

/-- Open spatial domain `{q | q 0 ≠ 0}` of the conservative 2d Ermakov potential. -/
def ermakovOpenDomain : Set (EuclideanSpace ℝ (Fin 2)) := {q | q 0 ≠ 0}

/-- Unapplied definitional unfolding of `ermakovOpenDomain`. -/
theorem ermakovOpenDomain_def :
    ermakovOpenDomain = {q : EuclideanSpace ℝ (Fin 2) | q 0 ≠ 0} := by rfl

/-- Membership characterization for `ermakovOpenDomain`. -/
@[simp, grind =]
theorem mem_ermakovOpenDomain {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ ermakovOpenDomain ↔ q 0 ≠ 0 := by rfl

/-- Openness of `ermakovOpenDomain`. -/
theorem isOpen_ermakovOpenDomain : IsOpen ermakovOpenDomain := by
  rw [ermakovOpenDomain_def]
  exact isOpen_ne.preimage (@EuclideanSpace.proj (Fin 2) ℝ _ 0).continuous

/-- Profile `N(u) = (F(u) + u ^ (-2) * G(u)) / 2` reconstructed from conservative `(F, G)`. -/
def conservativeErmakovProfile (F G : ℝ → ℝ) (u : ℝ) : ℝ :=
  (F u + u ^ (-2 : ℤ) * G u) / 2

/-- Unapplied definitional unfolding of `conservativeErmakovProfile`. -/
theorem conservativeErmakovProfile_def (F G : ℝ → ℝ) :
    conservativeErmakovProfile F G = fun u ↦ (F u + u ^ (-2 : ℤ) * G u) / 2 := by rfl

/-- Pointwise evaluation of `conservativeErmakovProfile`. -/
@[simp, grind =]
theorem conservativeErmakovProfile_apply (F G : ℝ → ℝ) (u : ℝ) :
    conservativeErmakovProfile F G u = (F u + u ^ (-2 : ℤ) * G u) / 2 := by rfl

/-- **Converse characterization of conservative 2d autonomous Ermakov potentials.**
If `V` is differentiable on `ermakovPositiveQuadrant` with negative gradient `(F(Y / X) / X ^ 3,
G(Y / X) / Y ^ 3)`, then `N = conservativeErmakovProfile F G` is differentiable on `(0, ∞)`,
`(F, G) = (conservativeErmakovF N, conservativeErmakovG N)` on `(0, ∞)`, and `V = ermakovPotential
N + c₀` on `ermakovPositiveQuadrant`. -/
theorem eq_ermakovPotential_add_const_of_conservative {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    {F G : ℝ → ℝ} (hV : DifferentiableOn ℝ V ermakovPositiveQuadrant)
    (hgrad0 : ∀ q ∈ ermakovPositiveQuadrant, gradient V q 0 = -(F (q 1 / q 0) / (q 0) ^ 3))
    (hgrad1 : ∀ q ∈ ermakovPositiveQuadrant, gradient V q 1 = -(G (q 1 / q 0) / (q 1) ^ 3)) :
    let N := conservativeErmakovProfile F G
    DifferentiableOn ℝ N (Ioi 0) ∧
      (∀ u > 0, F u = conservativeErmakovF N u ∧ G u = conservativeErmakovG N u) ∧
      ∃ c₀ : ℝ, ∀ q ∈ ermakovPositiveQuadrant, V q = ermakovPotential N q + c₀ := by
  intro N
  have hVat : ∀ q ∈ ermakovPositiveQuadrant, DifferentiableAt ℝ V q :=
    fun q hq ↦ (hV q hq).differentiableAt (isOpen_ermakovPositiveQuadrant.mem_nhds hq)
  have hray_deriv : ∀ {u r : ℝ}, 0 < u → 0 < r →
      HasDerivAt (fun s ↦ V !₂[s, u * s] - N u / s ^ 2) 0 r := by
    intro u r hu hr
    have hq : !₂[r, u * r] ∈ ermakovPositiveQuadrant := by simp [hr, mul_pos hu hr]
    have hv := hasDerivAt_comp_plane (x := fun s ↦ s) (y := fun s ↦ u * s) (hVat _ hq)
      (hasDerivAt_id' r) (((hasDerivAt_id' r).const_mul u).congr_deriv (mul_one u))
    have hpot : HasDerivAt (fun s : ℝ ↦ N u / s ^ 2) (-2 * N u / r ^ 3) r := by
      have hi := (((hasDerivAt_id' r).pow 2).inv (pow_ne_zero 2 hr.ne')).const_mul (N u)
      exact (hi.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (div_eq_mul_inv (N u) (s ^ 2)).symm)).congr_deriv
        (by dsimp; field_simp [hr.ne'])
    refine (hv.sub hpot).congr_deriv ?_
    have h0 : gradient V !₂[r, u * r] 0 = -(F u / r ^ 3) := by
      simpa [mul_div_cancel_right₀ u hr.ne'] using hgrad0 _ hq
    have h1 : gradient V !₂[r, u * r] 1 = -(G u / (u * r) ^ 3) := by
      simpa [mul_div_cancel_right₀ u hr.ne'] using hgrad1 _ hq
    rw [h0, h1]
    change -(F u / r ^ 3) * 1 + -(G u / (u * r) ^ 3) * u - -2 *
      conservativeErmakovProfile F G u / r ^ 3 = 0
    rw [conservativeErmakovProfile_apply, zpow_neg, zpow_ofNat]
    field_simp [hr.ne', hu.ne']; ring
  have hray_eq : ∀ {u r : ℝ}, 0 < u → 0 < r →
      V !₂[r, u * r] - N u / r ^ 2 = V !₂[1, u] - N u := fun hu hr ↦ by
    simpa using eq_of_hasDerivAt_zero_on_ordConnected ordConnected_Ioi
      (fun s hs ↦ hray_deriv hu hs) hr zero_lt_one
  have hN_formula : ∀ u > 0, N u = (4 / 3 : ℝ) * (V !₂[1, u] - V !₂[2, 2 * u]) := by
    intro u hu
    have h2 : V !₂[2, 2 * u] - N u / 4 = V !₂[1, u] - N u := by
      convert hray_eq hu zero_lt_two using 2 <;> ring_nf
    linarith
  have hN_deriv : ∀ u > 0, HasDerivAt N (-G u / u ^ 3) u := by
    intro u hu
    have hq1 : !₂[(1 : ℝ), u] ∈ ermakovPositiveQuadrant := by simp [hu]
    have hq2 : !₂[(2 : ℝ), 2 * u] ∈ ermakovPositiveQuadrant := by simp [mul_pos zero_lt_two hu]
    have hd1 := hasDerivAt_comp_plane (x := fun _ ↦ 1) (y := fun w ↦ w) (hVat _ hq1)
      (hasDerivAt_const u 1) (hasDerivAt_id' u)
    have hd2 := hasDerivAt_comp_plane (x := fun _ ↦ 2) (y := fun w ↦ 2 * w) (hVat _ hq2)
      (hasDerivAt_const u 2) (((hasDerivAt_id' u).const_mul 2).congr_deriv (mul_one 2))
    have hdiff := ((hd1.sub hd2).const_mul (4 / 3 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun w hw ↦ hN_formula w hw)
    refine hdiff.congr_deriv ?_
    have hg1 : gradient V !₂[(1 : ℝ), u] 1 = -(G u / u ^ 3) := by simpa using hgrad1 _ hq1
    have hg2 : gradient V !₂[(2 : ℝ), 2 * u] 1 = -(G u / (2 * u) ^ 3) := by
      have hdiv : (2 * u) / (2 : ℝ) = u := by ring
      simpa [hdiv] using hgrad1 _ hq2
    dsimp only; rw [hg1, hg2]; field_simp [hu.ne']; ring
  have hc_deriv : ∀ u > 0, HasDerivAt (fun w ↦ V !₂[1, w] - N w) 0 u := by
    intro u hu
    have hq1 : !₂[(1 : ℝ), u] ∈ ermakovPositiveQuadrant := by simp [hu]
    have hd1 := hasDerivAt_comp_plane (x := fun _ ↦ 1) (y := fun w ↦ w) (hVat _ hq1)
      (hasDerivAt_const u 1) (hasDerivAt_id' u)
    refine (hd1.sub (hN_deriv u hu)).congr_deriv ?_
    have hg1 : gradient V !₂[(1 : ℝ), u] 1 = -(G u / u ^ 3) := by simpa using hgrad1 _ hq1
    dsimp only; rw [hg1]; ring
  refine ⟨fun u hu ↦ (hN_deriv u hu).differentiableAt.differentiableWithinAt,
    fun u hu ↦ ?_, ⟨V !₂[1, 1] - N 1, fun q hq ↦ ?_⟩⟩
  · have hdN : deriv N u = -G u / u ^ 3 := (hN_deriv u hu).deriv
    refine ⟨?_, by rw [conservativeErmakovG_apply, hdN]; field_simp [hu.ne']⟩
    rw [conservativeErmakovF_apply, hdN]
    change F u = 2 * conservativeErmakovProfile F G u + u * (-G u / u ^ 3)
    rw [conservativeErmakovProfile_apply, zpow_neg, zpow_ofNat]; field_simp [hu.ne']; ring
  · rw [mem_ermakovPositiveQuadrant] at hq
    have hu : 0 < q 1 / q 0 := div_pos hq.2 hq.1
    have hhc := eq_of_hasDerivAt_zero_on_ordConnected ordConnected_Ioi
      (fun w hw ↦ hc_deriv w hw) hu zero_lt_one
    have hqr : !₂[q 0, (q 1 / q 0) * q 0] = q := ext_plane rfl (div_mul_cancel₀ (q 1) hq.1.ne')
    have hray := hray_eq hu hq.1
    rw [hqr, ← ermakovPotential_apply N q, hhc] at hray
    linarith

/-! ### 2. The Homothetic Lie Algebra of 2d Euclidean Space -/

/-- Translation Killing vector field `\partial_X = (1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclidTransX (q : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[1, 0]

/-- Unapplied definitional unfolding of `euclidTransX`. -/
theorem euclidTransX_def :
    euclidTransX = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[1, 0] := by rfl

/-- Pointwise evaluation of `euclidTransX`. -/
@[simp, grind =]
theorem euclidTransX_apply (q : EuclideanSpace ℝ (Fin 2)) :
    euclidTransX q =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[1, 0] := by rfl

/-- Translation Killing vector field `\partial_Y = (0, 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclidTransY (q : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[0, 1]

/-- Unapplied definitional unfolding of `euclidTransY`. -/
theorem euclidTransY_def :
    euclidTransY = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[0, 1] := by rfl

/-- Pointwise evaluation of `euclidTransY`. -/
@[simp, grind =]
theorem euclidTransY_apply (q : EuclideanSpace ℝ (Fin 2)) :
    euclidTransY q =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[0, 1] := by rfl

/-- Rotation Killing vector field `Y \partial_X - X \partial_Y = (Y, -X)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def euclidRot (q : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[q 1, -q 0]

/-- Unapplied definitional unfolding of `euclidRot`. -/
theorem euclidRot_def :
    euclidRot = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[q 1, -q 0] := by rfl

/-- Pointwise evaluation of `euclidRot`. -/
@[simp, grind =]
theorem euclidRot_apply (q : EuclideanSpace ℝ (Fin 2)) :
    euclidRot q =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[q 1, -q 0] := by rfl

/-- Radial homothetic vector field `X \partial_X + Y \partial_Y = (X, Y)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def euclidRadialHV (q : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q :=
  (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm q

/-- Unapplied definitional unfolding of `euclidRadialHV`. -/
theorem euclidRadialHV_def :
    euclidRadialHV = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm q := by rfl

/-- Pointwise evaluation of `euclidRadialHV`. -/
@[simp, grind =]
theorem euclidRadialHV_apply (q : EuclideanSpace ℝ (Fin 2)) :
    euclidRadialHV q = (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm q := by rfl

/-- Quadratic potential `\Phi(X, Y) = ‖q‖ ^ 2 / 2` generating `euclidRadialHV`. -/
def euclidRadialPotential (q : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖q‖ ^ 2 / 2

/-- Unapplied definitional unfolding of `euclidRadialPotential`. -/
theorem euclidRadialPotential_def :
    euclidRadialPotential = fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q‖ ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `euclidRadialPotential`. -/
@[simp, grind =]
theorem euclidRadialPotential_apply (q : EuclideanSpace ℝ (Fin 2)) :
    euclidRadialPotential q = ‖q‖ ^ 2 / 2 := by rfl

/-- Smoothness (`C^∞`) of `euclidRadialPotential` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contMDiff_euclidRadialPotential :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ euclidRadialPotential := by
  rw [contMDiff_iff_contDiff]
  have h : euclidRadialPotential = fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 ^ 2 + q 1 ^ 2) / 2 :=
    funext fun q ↦ by rw [euclidRadialPotential_apply, norm_sq_euclideanPlane]
  rw [h]
  exact ((((@EuclideanSpace.proj (Fin 2) ℝ _ 0).contDiff.pow 2).add
    ((@EuclideanSpace.proj (Fin 2) ℝ _ 1).contDiff.pow 2)).div_const 2)

private lemma mgradient_plane_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {g₀ g₁ : ℝ}
    (hf : HasFDerivAt f
      (g₀ • @EuclideanSpace.proj (Fin 2) ℝ _ 0 + g₁ • @EuclideanSpace.proj (Fin 2) ℝ _ 1) q) :
    mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f q =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm !₂[g₀, g₁] := by
  have hg : HasGradientAt f !₂[g₀, g₁] q := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hf.congr_fderiv ?_
    ext w; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← hg.gradient]
  exact mgradient_eq_gradient_of_eq rfl f q

/-- `euclidTransX` is the Riemannian gradient of `q ↦ q 0`. -/
theorem euclidTransX_eq_mgradient :
    euclidTransX = mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q ↦ q 0) := by
  ext q : 1; rw [euclidTransX_apply]; symm
  exact mgradient_plane_of_hasFDerivAt
    (by simpa using (@EuclideanSpace.proj (Fin 2) ℝ _ 0).hasFDerivAt (x := q))

/-- `euclidTransY` is the Riemannian gradient of `q ↦ q 1`. -/
theorem euclidTransY_eq_mgradient :
    euclidTransY = mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q ↦ q 1) := by
  ext q : 1; rw [euclidTransY_apply]; symm
  exact mgradient_plane_of_hasFDerivAt
    (by simpa using (@EuclideanSpace.proj (Fin 2) ℝ _ 1).hasFDerivAt (x := q))

/-- `euclidRadialHV` is the Riemannian gradient of `euclidRadialPotential`. -/
theorem euclidRadialHV_eq_mgradient :
    euclidRadialHV = mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidRadialPotential := by
  ext q : 1; rw [euclidRadialHV_apply]; symm
  have hp₀ := (@EuclideanSpace.proj (Fin 2) ℝ _ 0).hasFDerivAt (x := q)
  have hp₁ := (@EuclideanSpace.proj (Fin 2) ℝ _ 1).hasFDerivAt (x := q)
  have hf : HasFDerivAt euclidRadialPotential
      (q 0 • @EuclideanSpace.proj (Fin 2) ℝ _ 0 + q 1 • @EuclideanSpace.proj (Fin 2) ℝ _ 1) q := by
    have hfun : euclidRadialPotential =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x 0 * x 0 + x 1 * x 1) := by
      ext x; rw [euclidRadialPotential_apply, norm_sq_euclideanPlane]; ring
    rw [hfun]
    refine (((hp₀.fun_mul hp₀).add (hp₁.fun_mul hp₁)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext w; simp [smul_eq_mul]; ring
  exact (mgradient_plane_of_hasFDerivAt hf).trans
    (congrArg _ (ext_plane (p := !₂[q 0, q 1]) (r := q) rfl rfl))

/-- `euclidTransX` is a Killing vector field on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isKillingField_euclidTransX :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidTransX := by
  rw [← isConformalKillingFieldWith_zero_iff, isConformalKillingFieldWith_model_space_iff]
  simp only [euclidTransX_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨contDiff_const, fun _ _ ↦ by simp⟩

/-- `euclidTransY` is a Killing vector field on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isKillingField_euclidTransY :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidTransY := by
  rw [← isConformalKillingFieldWith_zero_iff, isConformalKillingFieldWith_model_space_iff]
  simp only [euclidTransY_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨contDiff_const, fun _ _ ↦ by simp⟩

/-- `euclidRot` is a Killing vector field on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isKillingField_euclidRot :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidRot := by
  let rotCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (@EuclideanSpace.proj (Fin 2) ℝ _ 1).smulRight (EuclideanSpace.single 0 (1 : ℝ)) -
      (@EuclideanSpace.proj (Fin 2) ℝ _ 0).smulRight (EuclideanSpace.single 1 (1 : ℝ))
  have hrot_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y (euclidRot y)) = rotCLM := by
    ext y i; rw [euclidRot_apply, ContinuousLinearEquiv.apply_symm_apply]
    fin_cases i <;> simp [rotCLM]
  rw [← isConformalKillingFieldWith_zero_iff, isConformalKillingFieldWith_model_space_iff, hrot_eq]
  refine ⟨rotCLM.contDiff, fun x u ↦ ?_⟩
  rw [rotCLM.fderiv, Pi.zero_apply, zero_mul, inner_euclideanPlane]; simp [rotCLM]; ring

/-- `euclidRot` is a **non-gradient** Killing vector field: no differentiable scalar function
`\Phi` on `EuclideanSpace ℝ (Fin 2)` satisfies `euclidRot = mgradient \Phi`. -/
theorem not_exists_mgradient_euclidRot :
    ¬ ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      Differentiable ℝ Φ ∧ euclidRot = mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ := by
  rintro ⟨Φ, hΦ, hgrad⟩
  have hg : ∀ q : EuclideanSpace ℝ (Fin 2), gradient Φ q = !₂[q 1, -q 0] := fun q ↦ by
    have hq := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) (congrFun hgrad q)
    rw [euclidRot_apply, ContinuousLinearEquiv.apply_symm_apply] at hq
    exact (mgradient_eq_gradient_of_eq rfl Φ q).symm.trans hq.symm
  have he1 : Φ !₂[0, 0] = Φ !₂[1, 0] := eq_of_hasDerivAt_zero_Icc zero_lt_one fun t _ ↦
    (hasDerivAt_comp_plane (x := fun s ↦ s) (y := fun _ ↦ 0) (hΦ _) (hasDerivAt_id' t)
      (hasDerivAt_const t 0)).congr_deriv (by dsimp only; rw [hg]; simp)
  have he2 : Φ !₂[1, 0] + 0 = Φ !₂[1, 1] + 1 := eq_of_hasDerivAt_zero_Icc zero_lt_one fun t _ ↦
    ((hasDerivAt_comp_plane (x := fun _ ↦ 1) (y := fun s ↦ s) (hΦ _) (hasDerivAt_const t 1)
      (hasDerivAt_id' t)).add (hasDerivAt_id' t)).congr_deriv (by dsimp only; rw [hg]; simp)
  have he3 : Φ !₂[0, 0] = Φ !₂[0, 1] := eq_of_hasDerivAt_zero_Icc zero_lt_one fun t _ ↦
    (hasDerivAt_comp_plane (x := fun _ ↦ 0) (y := fun s ↦ s) (hΦ _) (hasDerivAt_const t 0)
      (hasDerivAt_id' t)).congr_deriv (by dsimp only; rw [hg]; simp)
  have he4 : Φ !₂[0, 1] - 0 = Φ !₂[1, 1] - 1 := eq_of_hasDerivAt_zero_Icc zero_lt_one fun t _ ↦
    ((hasDerivAt_comp_plane (x := fun s ↦ s) (y := fun _ ↦ 1) (hΦ _) (hasDerivAt_id' t)
      (hasDerivAt_const t 1)).sub (hasDerivAt_id' t)).congr_deriv (by dsimp only; rw [hg]; simp)
  linarith

/-- `euclidRadialHV` is homothetic with unit homothety factor `1`. -/
theorem isHomotheticFieldWith_euclidRadialHV :
    IsHomotheticFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 euclidRadialHV := by
  rw [euclidRadialHV_def]; exact isHomotheticFieldWith_euclideanRadial

/-- `euclidRadialHV` is not a Killing vector field on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isKillingField_euclidRadialHV :
    ¬ IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidRadialHV := by
  rw [euclidRadialHV_def]; exact not_isKillingField_euclideanRadial

/-- Linear independence over `ℝ` of `(euclidTransX, euclidTransY, euclidRot, euclidRadialHV)`. -/
theorem linearIndependent_euclidHomotheticBasis :
    LinearIndependent ℝ ![euclidTransX, euclidTransY, euclidRot, euclidRadialHV] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval_at : ∀ q : EuclideanSpace ℝ (Fin 2),
      c 0 • !₂[(1 : ℝ), 0] + c 1 • !₂[(0 : ℝ), 1] +
        c 2 • !₂[q 1, -q 0] + c 3 • q = 0 := fun q ↦ by
    have hq := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) (congrFun hc q)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, map_add, map_smul, map_zero,
      euclidTransX_apply, euclidTransY_apply, euclidRot_apply, euclidRadialHV_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hq
    simpa [add_assoc] using hq
  have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (eval_at 0)
  have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (eval_at 0)
  have h10 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (eval_at !₂[1, 0])
  have h11 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (eval_at !₂[1, 0])
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  intro i; fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- **Complete classification of Killing vector fields on `EuclideanSpace ℝ (Fin 2)`.** -/
theorem isKillingField_euclideanPlane_iff
    {B : Π q : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q} :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) B ↔
      ∃ b₁ b₂ ω₀ : ℝ, B = b₁ • euclidTransX + b₂ • euclidTransY + ω₀ • euclidRot := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · rw [← isConformalKillingFieldWith_zero_iff, isConformalKillingFieldWith_model_space_iff] at hB
    obtain ⟨hZ_smooth, hZ_diag⟩ := hB
    set Z : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y (B y)
    have hdiag : ∀ x u, inner ℝ (fderiv ℝ Z x u) u = 0 := fun x u ↦ by simpa [Z] using hZ_diag x u
    have hskew : ∀ x u v, inner ℝ (fderiv ℝ Z x u) v = -inner ℝ (fderiv ℝ Z x v) u := by
      intro x u v
      have hp := hdiag x (u + v)
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, hdiag x u, hdiag x v] at hp
      linarith
    have hf'_smooth : ContDiff ℝ ∞ (fderiv ℝ Z) := hZ_smooth.fderiv_right (m := ∞) (by simp)
    have hf''_zero : ∀ x, fderiv ℝ (fderiv ℝ Z) x = 0 := by
      intro x
      have hsymm : IsSymmSndFDerivAt ℝ Z x :=
        hZ_smooth.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
      have hd_inner : ∀ u v, HasFDerivAt (fun y ↦ inner ℝ (fderiv ℝ Z y u) v)
          ((innerSL ℝ v).comp ((ContinuousLinearMap.apply ℝ _ u).comp
            (fderiv ℝ (fderiv ℝ Z) x))) x := fun u v ↦ by
        have h1 := (hf'_smooth.differentiable (by simp) x).hasFDerivAt
        have h2 := ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) u).hasFDerivAt).comp
          x h1
        simpa [Function.comp_def, real_inner_comm v] using ((innerSL ℝ v).hasFDerivAt).comp x h2
      have hskew2 : ∀ w u v,
          inner ℝ (fderiv ℝ (fderiv ℝ Z) x w u) v =
            -inner ℝ (fderiv ℝ (fderiv ℝ Z) x w v) u := fun w u v ↦ by
        have hsum : (fun y ↦ inner ℝ (fderiv ℝ Z y u) v + inner ℝ (fderiv ℝ Z y v) u) =
            fun _ ↦ (0 : ℝ) := funext fun y ↦ by linarith [hskew y u v]
        have hd := (hd_inner u v).fun_add (hd_inner v u)
        rw [hsum] at hd
        have h0 := ContinuousLinearMap.ext_iff.mp (hd.unique (hasFDerivAt_const (0 : ℝ) x)) w
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          innerSL_apply_apply, zero_apply] at h0
        rw [real_inner_comm _ v, real_inner_comm _ u] at h0
        linarith
      refine ContinuousLinearMap.ext fun w ↦ ContinuousLinearMap.ext fun i ↦
        inner_self_eq_zero (𝕜 := ℝ) |>.mp ?_
      have b1 := hskew2 w i (fderiv ℝ (fderiv ℝ Z) x w i)
      have b2 : inner ℝ (fderiv ℝ (fderiv ℝ Z) x w (fderiv ℝ (fderiv ℝ Z) x w i)) i =
          inner ℝ (fderiv ℝ (fderiv ℝ Z) x (fderiv ℝ (fderiv ℝ Z) x w i) w) i := by
        rw [hsymm.eq w _]
      have b3 := hskew2 (fderiv ℝ (fderiv ℝ Z) x w i) w i
      have b4 : inner ℝ (fderiv ℝ (fderiv ℝ Z) x (fderiv ℝ (fderiv ℝ Z) x w i) i) w =
          inner ℝ (fderiv ℝ (fderiv ℝ Z) x i (fderiv ℝ (fderiv ℝ Z) x w i)) w := by
        rw [hsymm.eq _ i]
      have b5 := hskew2 i (fderiv ℝ (fderiv ℝ Z) x w i) w
      have b6 : inner ℝ (fderiv ℝ (fderiv ℝ Z) x i w) (fderiv ℝ (fderiv ℝ Z) x w i) =
          inner ℝ (fderiv ℝ (fderiv ℝ Z) x w i) (fderiv ℝ (fderiv ℝ Z) x w i) := by
        rw [hsymm.eq i w]
      linarith
    have hf'_const : ∀ x, fderiv ℝ Z x = fderiv ℝ Z 0 :=
      fun x ↦ is_const_of_fderiv_eq_zero (hf'_smooth.differentiable (by simp)) hf''_zero x 0
    have hZ_aff : Z = fun q ↦ Z 0 + fderiv ℝ Z 0 q :=
      eq_of_fderiv_eq (hZ_smooth.differentiable (by simp))
        ((differentiable_const (Z 0)).add (fderiv ℝ Z 0).differentiable)
        (fun x ↦ by rw [fderiv_const_add, (fderiv ℝ Z 0).fderiv, hf'_const x]) 0 (by simp)
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let L := fderiv ℝ Z 0
    have hL00 : L e₀ 0 = 0 := by
      have h := hdiag 0 e₀; rw [inner_euclideanPlane] at h; simpa [L, e₀] using h
    have hL11 : L e₁ 1 = 0 := by
      have h := hdiag 0 e₁; rw [inner_euclideanPlane] at h; simpa [L, e₁] using h
    have hL10 : L e₀ 1 = -(L e₁ 0) := by
      have h := hskew 0 e₀ e₁
      rw [inner_euclideanPlane, inner_euclideanPlane] at h; simpa [L, e₀, e₁] using h
    refine ⟨Z 0 0, Z 0 1, L e₁ 0, ?_⟩
    ext q : 1
    apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).injective
    have hq_decomp : q = q 0 • e₀ + q 1 • e₁ := ext_plane (by simp [e₀, e₁]) (by simp [e₀, e₁])
    have hZq : Z q = Z 0 + (q 0 • L e₀ + q 1 • L e₁) := by
      calc Z q = Z 0 + L q := congrFun hZ_aff q
        _ = Z 0 + L (q 0 • e₀ + q 1 • e₁) := by rw [← hq_decomp]
        _ = Z 0 + (q 0 • L e₀ + q 1 • L e₁) := by rw [map_add, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, euclidTransX_apply,
      euclidTransY_apply, euclidRot_apply, ContinuousLinearEquiv.apply_symm_apply]
    change Z q = _
    rw [hZq]
    exact ext_plane (by simp [hL00]; ring) (by simp [hL11, hL10]; ring)
  · rintro ⟨b₁, b₂, ω₀, rfl⟩
    rw [← isHomotheticFieldWith_zero_iff]
    simpa using ((isKillingField_euclidTransX.isHomotheticFieldWith_zero.const_smul b₁).add
      (isKillingField_euclidTransY.isHomotheticFieldWith_zero.const_smul b₂)).add
      (isKillingField_euclidRot.isHomotheticFieldWith_zero.const_smul ω₀)

/-- **Complete classification of homothetic vector fields with factor `\psi` on
`EuclideanSpace ℝ (Fin 2)`.** -/
theorem isHomotheticFieldWith_euclideanPlane_iff {ψ : ℝ}
    {B : Π q : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q} :
    IsHomotheticFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ψ B ↔
      ∃ b₁ b₂ ω₀ : ℝ,
        B = b₁ • euclidTransX + b₂ • euclidTransY + ω₀ • euclidRot + ψ • euclidRadialHV := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · have hK : IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (B - ψ • euclidRadialHV) := by
      rw [← isHomotheticFieldWith_zero_iff]
      simpa using hB.sub (isHomotheticFieldWith_euclidRadialHV.const_smul ψ)
    obtain ⟨b₁, b₂, ω₀, hsub⟩ := isKillingField_euclideanPlane_iff.mp hK
    exact ⟨b₁, b₂, ω₀, eq_add_of_sub_eq hsub⟩
  · rintro ⟨b₁, b₂, ω₀, rfl⟩
    have hK : IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (b₁ • euclidTransX + b₂ • euclidTransY + ω₀ • euclidRot) :=
      isKillingField_euclideanPlane_iff.mpr ⟨b₁, b₂, ω₀, rfl⟩
    simpa using hK.isHomotheticFieldWith_zero.add
      (isHomotheticFieldWith_euclidRadialHV.const_smul ψ)

/-- **Complete classification of the 4d homothetic Lie algebra of `EuclideanSpace ℝ (Fin 2)`.** -/
theorem isHomotheticField_euclideanPlane_iff
    {B : Π q : EuclideanSpace ℝ (Fin 2), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q} :
    IsHomotheticField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) B ↔
      ∃ b₁ b₂ ω₀ ψ : ℝ,
        B = b₁ • euclidTransX + b₂ • euclidTransY + ω₀ • euclidRot + ψ • euclidRadialHV := by
  rw [isHomotheticField_iff]
  exact ⟨fun ⟨ψ, hB⟩ ↦ let ⟨b₁, b₂, ω₀, h⟩ := isHomotheticFieldWith_euclideanPlane_iff.mp hB
    ⟨b₁, b₂, ω₀, ψ, h⟩,
    fun ⟨b₁, b₂, ω₀, ψ, h⟩ ↦ ⟨ψ, isHomotheticFieldWith_euclideanPlane_iff.mpr ⟨b₁, b₂, ω₀, h⟩⟩⟩

/-! ### 3. Subsection 4.1: Time-Translation Generator `\partial_T` (`eq.PNerm1`) -/

/-- Manifold smoothness of `ermakovPotential N` on `ermakovOpenDomain` for `C^n` profiles `N`. -/
theorem contMDiffOn_ermakovPotential {n : WithTop ℕ∞} {N : ℝ → ℝ} (hN : ContDiff ℝ n N) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) n (ermakovPotential N) ermakovOpenDomain := by
  rw [ermakovOpenDomain_def]
  exact contMDiffOn_iff_contDiffOn.mpr (contDiffOn_ermakovPotential hN)

/-- Riemannian Hamiltonian of `ermakovPotential N` on `EuclideanSpace ℝ (Fin 2)` (`eq.PNerm1`). -/
theorem riemannianHamiltonian_ermakovPotential (N : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    riemannianHamiltonian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) q
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) =
      ermakovHamiltonian N q v := by
  rw [riemannianHamiltonian_apply, ermakovHamiltonian_apply, norm_tangentSpace_vectorSpace]; rfl

private theorem riemannianHamiltonian_ermakovPotential_curveVelocity (N : ℝ → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    riemannianHamiltonian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) (q T)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q T) =
      ermakovHamiltonian N (q T) (deriv q T) := by
  rw [riemannianHamiltonian_apply, ermakovHamiltonian_apply, norm_tangentSpace_vectorSpace,
    NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv]

/-- **Subsection 4.1 Case 1 point Noether symmetry (`\mathbf{A}_1 = \partial_T`, `f_1 = 0`).** -/
theorem isPointNoetherSymmetryOn_ermakov_case1 (N : ℝ → ℝ) :
    IsPointNoetherSymmetryOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N)
      ermakovOpenDomain (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  isPointNoetherSymmetryOn_case1 (ermakovPotential N) ermakovOpenDomain

/-- Case 1 Noether first integral of `ermakovPotential N` equals `ermakovHamiltonian`
(`\label{eq.PNerm1}`). -/
theorem noetherFirstIntegral_ermakov_case1 (N : ℝ → ℝ) (T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    noetherFirstIntegral 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N)
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) T q
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) =
      ermakovHamiltonian N q v := by
  rw [noetherFirstIntegral_case1, riemannianHamiltonian_ermakovPotential]

/-- Conservation of `ermakovHamiltonian` along `IsAutonomousConservativeSolOn` via Theorem 1
Case 1 (`\label{eq.PNerm1}`). -/
theorem hasDerivAt_ermakovHamiltonian_of_pointNoether {N : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {T : ℝ} (hN : ContDiff ℝ 1 N)
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovPotential N) ermakovOpenDomain q J)
    (hJ : IsOpen J) (hT : T ∈ J) :
    HasDerivAt (fun s ↦ ermakovHamiltonian N (q s) (deriv q s)) 0 T := by
  simpa only [riemannianHamiltonian_ermakovPotential_curveVelocity] using
    hsol.hasDerivAt_riemannianHamiltonian isOpen_ermakovOpenDomain hJ
      (contMDiffOn_ermakovPotential hN) hT

/-- Constancy of `ermakovHamiltonian` on open preconnected intervals via Theorem 1 Case 1. -/
theorem ermakovHamiltonian_eq_on_of_pointNoether {N : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {T₁ T₂ : ℝ} (hN : ContDiff ℝ 1 N)
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovPotential N) ermakovOpenDomain q J)
    (hJ : IsOpen J) (hconn : IsPreconnected J) (hT₁ : T₁ ∈ J) (hT₂ : T₂ ∈ J) :
    ermakovHamiltonian N (q T₁) (deriv q T₁) = ermakovHamiltonian N (q T₂) (deriv q T₂) :=
  hJ.is_const_of_deriv_eq_zero hconn
    (fun _ hs ↦ (hasDerivAt_ermakovHamiltonian_of_pointNoether hN hsol hJ hs).differentiableAt
      |>.differentiableWithinAt)
    (fun _ hs ↦ (hasDerivAt_ermakovHamiltonian_of_pointNoether hN hsol hJ hs).deriv) hT₁ hT₂

/-! ### 4. Subsection 4.2: Radial Homothetic Vector `X \partial_X + Y \partial_Y` -/

/-- Euler degree-`(-2)` homogeneity `X V_{,X} + Y V_{,Y} + 2 V = 0` on `ermakovOpenDomain`. -/
theorem inner_gradient_ermakovPotential {N : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ ermakovOpenDomain) (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    inner ℝ q (gradient (ermakovPotential N) q) + 2 * ermakovPotential N q = 0 := by
  have hq0 : q 0 ≠ 0 := mem_ermakovOpenDomain.mp hq
  rw [inner_euclideanPlane, gradient_ermakovPotential_zero hq0 hN,
    gradient_ermakovPotential_one hq0 hN, ermakovPotential_apply]
  field_simp [hq0]; ring

/-- Riemannian Euler identity `⟪euclidRadialHV q, ∇(ermakovPotential N) q⟫ + 2 V(q) = 0`. -/
theorem inner_euclidRadialHV_mgradient_ermakovPotential {N : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ ermakovOpenDomain)
    (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    inner ℝ (euclidRadialHV q)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) q) +
      2 * ermakovPotential N q = 0 := by
  rw [inner_tangentSpace_vectorSpace, euclidRadialHV_apply,
    show NormedSpace.fromTangentSpace q
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm q) = q from
      ContinuousLinearEquiv.apply_symm_apply _ q,
    NormedSpace.fromTangentSpace_apply, mgradient_eq_gradient_of_eq rfl (ermakovPotential N) q]
  exact inner_gradient_ermakovPotential hq hN

/-- Substituting `ermakovPotential N` and `euclidRadialHV` into `B_a V^{,a} + 2 V + c₁ = 0` forces
`c₁ = 0` (`main.tex:310–313`). -/
theorem inner_euclidRadialHV_mgradient_ermakovPotential_add_eq_zero_iff {N : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {c₁ : ℝ} (hq : q ∈ ermakovOpenDomain)
    (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    inner ℝ (euclidRadialHV q)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) q) +
      2 * ermakovPotential N q + c₁ = 0 ↔ c₁ = 0 := by
  rw [inner_euclidRadialHV_mgradient_ermakovPotential hq hN, zero_add]

/-- Time-dependent homothetic first integral `I₂(T, q, v) = 2 T H(q, v) - (X X' + Y Y')`
(`\label{eq.PNerm2b}`). -/
def ermakovI2 (N : ℝ → ℝ) (T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * T * ermakovHamiltonian N q v - inner ℝ q v

/-- Unapplied definitional unfolding of `ermakovI2`. -/
theorem ermakovI2_def (N : ℝ → ℝ) :
    ermakovI2 N = fun T q v ↦ 2 * T * ermakovHamiltonian N q v - inner ℝ q v := by rfl

/-- Pointwise evaluation of `ermakovI2`. -/
@[simp, grind =]
theorem ermakovI2_apply (N : ℝ → ℝ) (T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    ermakovI2 N T q v = 2 * T * ermakovHamiltonian N q v - inner ℝ q v := by rfl

/-- `noetherIntegralCase2` for `\psi_B = 1`, `B = euclidRadialHV`, `c₁ = 0` equals `ermakovI2`. -/
theorem noetherIntegralCase2_ermakov (N : ℝ → ℝ) (T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    noetherIntegralCase2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) 1 euclidRadialHV 0
        T q ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) =
      ermakovI2 N T q v := by
  rw [noetherIntegralCase2_apply, riemannianHamiltonian_ermakovPotential,
    inner_tangentSpace_vectorSpace, euclidRadialHV_apply, ermakovI2_apply]
  have h1 : NormedSpace.fromTangentSpace q
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm q) = q :=
    ContinuousLinearEquiv.apply_symm_apply _ q
  have h2 : NormedSpace.fromTangentSpace q
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) = v :=
    ContinuousLinearEquiv.apply_symm_apply _ v
  rw [h1, h2]; ring

private theorem noetherIntegralCase2_ermakov_curveVelocity (N : ℝ → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    noetherIntegralCase2 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) 1 euclidRadialHV 0
        T (q T) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q T) =
      ermakovI2 N T (q T) (deriv q T) := by
  rw [noetherIntegralCase2_apply, riemannianHamiltonian_ermakovPotential_curveVelocity,
    inner_tangentSpace_vectorSpace, euclidRadialHV_apply, ermakovI2_apply]
  have h1 : NormedSpace.fromTangentSpace (q T)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (q T)).symm (q T)) = q T :=
    ContinuousLinearEquiv.apply_symm_apply _ (q T)
  have h2 : NormedSpace.fromTangentSpace (q T)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q T) = deriv q T := by
    rw [NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv]
  rw [h1, h2]; ring

/-- **Subsection 4.2 Case 2 point Noether symmetry (`2 T \partial_T + X \partial_X + Y \partial_Y`,
`f_2 = 0`, `\label{eq.PNerm2a}`).** -/
theorem isPointNoetherSymmetryOn_ermakov_case2 {N : ℝ → ℝ}
    (hN : ∀ q ∈ ermakovOpenDomain, DifferentiableAt ℝ N (q 1 / q 0)) :
    IsPointNoetherSymmetryOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N)
      ermakovOpenDomain (fun T _ ↦ 2 * T) (fun _ q ↦ euclidRadialHV q) (fun _ _ ↦ 0) := by
  simpa only [mul_one, zero_mul] using
    isPointNoetherSymmetryOn_homothetic_one (V := ermakovPotential N) (U := ermakovOpenDomain)
      (c₁ := 0) isHomotheticFieldWith_euclidRadialHV fun q hq ↦ by
        rw [add_zero]; exact inner_euclidRadialHV_mgradient_ermakovPotential hq (hN q hq)

/-- Conservation of `ermakovI2` along `IsAutonomousConservativeSolOn` via Theorem 1 Case 2
(`\label{eq.PNerm2b}`). -/
theorem hasDerivAt_ermakovI2_of_pointNoether {N : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {T : ℝ} (hN : ContDiff ℝ 1 N)
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovPotential N) ermakovOpenDomain q J)
    (hJ : IsOpen J) (hT : T ∈ J) :
    HasDerivAt (fun s ↦ ermakovI2 N s (q s) (deriv q s)) 0 T := by
  have hcond : ∀ y ∈ ermakovOpenDomain,
      inner ℝ (euclidRadialHV y)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) y) +
        2 * 1 * ermakovPotential N y + 0 = 0 := fun y hy ↦ by
    rw [mul_one, add_zero]
    exact inner_euclidRadialHV_mgradient_ermakovPotential hy
      (hN.differentiable one_ne_zero (y 1 / y 0))
  simpa only [noetherIntegralCase2_ermakov_curveVelocity] using
    hasDerivAt_noetherIntegralCase2_eq_zero_on isHomotheticFieldWith_euclidRadialHV hcond hsol
      isOpen_ermakovOpenDomain hJ (contMDiffOn_ermakovPotential hN) hT

/-- Constancy of `ermakovI2` on open preconnected intervals via Theorem 1 Case 2. -/
theorem ermakovI2_eq_on_of_pointNoether {N : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {T₁ T₂ : ℝ} (hN : ContDiff ℝ 1 N)
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovPotential N) ermakovOpenDomain q J)
    (hJ : IsOpen J) (hconn : IsPreconnected J) (hT₁ : T₁ ∈ J) (hT₂ : T₂ ∈ J) :
    ermakovI2 N T₁ (q T₁) (deriv q T₁) = ermakovI2 N T₂ (q T₂) (deriv q T₂) :=
  hJ.is_const_of_deriv_eq_zero hconn
    (fun _ hs ↦ (hasDerivAt_ermakovI2_of_pointNoether hN hsol hJ hs).differentiableAt
      |>.differentiableWithinAt)
    (fun _ hs ↦ (hasDerivAt_ermakovI2_of_pointNoether hN hsol hJ hs).deriv) hT₁ hT₂

/-- Minimal-regularity pointwise conservation `dI₂ / dT = 0` along trajectories of
`ermakovPotential N`. -/
theorem hasDerivAt_ermakovI2 {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hq0 : q T 0 ≠ 0) (hq : DifferentiableAt ℝ q T) (hdq : DifferentiableAt ℝ (deriv q) T)
    (hN : DifferentiableAt ℝ N (q T 1 / q T 0))
    (hode : deriv (deriv q) T = -gradient (ermakovPotential N) (q T)) :
    HasDerivAt (fun s ↦ ermakovI2 N s (q s) (deriv q s)) 0 T := by
  simp_rw [ermakovI2_apply]
  have htH : HasDerivAt (fun s ↦ 2 * s * ermakovHamiltonian N (q s) (deriv q s))
      (2 * ermakovHamiltonian N (q T) (deriv q T)) T :=
    (((hasDerivAt_id' T).const_mul 2).mul
      (hasDerivAt_ermakovHamiltonian hq0 hq hdq hN hode)).congr_deriv (by ring)
  have hinn : HasDerivAt (fun s ↦ inner ℝ (q s) (deriv q s))
      (deriv q T 0 * deriv q T 0 + q T 0 * deriv (deriv q) T 0 +
        (deriv q T 1 * deriv q T 1 + q T 1 * deriv (deriv q) T 1)) T := by
    rw [funext fun s ↦ inner_euclideanPlane (q s) (deriv q s)]
    exact ((hasDerivAt_coord hq 0).mul (hasDerivAt_coord hdq 0)).add
      ((hasDerivAt_coord hq 1).mul (hasDerivAt_coord hdq 1))
  refine (htH.sub hinn).congr_deriv ?_
  have hdd0 : deriv (deriv q) T 0 = -gradient (ermakovPotential N) (q T) 0 := by rw [hode]; rfl
  have hdd1 : deriv (deriv q) T 1 = -gradient (ermakovPotential N) (q T) 1 := by rw [hode]; rfl
  have heuler := inner_gradient_ermakovPotential (N := N) (mem_ermakovOpenDomain.mpr hq0) hN
  rw [inner_euclideanPlane] at heuler
  rw [ermakovHamiltonian_apply, norm_sq_euclideanPlane, hdd0, hdd1]; linarith

/-- Constancy of `ermakovI2` on order-connected time intervals under minimal pointwise regularity.
-/
theorem ermakovI2_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq0 : ∀ s ∈ J, q s 0 ≠ 0) (hq : ∀ s ∈ J, DifferentiableAt ℝ q s)
    (hdq : ∀ s ∈ J, DifferentiableAt ℝ (deriv q) s)
    (hN : ∀ s ∈ J, DifferentiableAt ℝ N (q s 1 / q s 0))
    (hode : ∀ s ∈ J, deriv (deriv q) s = -gradient (ermakovPotential N) (q s))
    {T T₀ : ℝ} (hT : T ∈ J) (hT₀ : T₀ ∈ J) :
    ermakovI2 N T (q T) (deriv q T) = ermakovI2 N T₀ (q T₀) (deriv q T₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun s hs ↦ hasDerivAt_ermakovI2 (hq0 s hs) (hq s hs) (hdq s hs) (hN s hs) (hode s hs)) hT hT₀

/-! #### Functional Independence of `(I_0, H, I_2)` and Superintegrability (`main.tex:324`) -/

/-- Bundled triple `(I₀, H, I₂)` of first integrals on phase space at time `T`. -/
def ermakovTripleFI (N : ℝ → ℝ) (T : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![ermakovI0 N z.1 z.2, ermakovHamiltonian N z.1 z.2, ermakovI2 N T z.1 z.2]

/-- Unapplied definitional unfolding of `ermakovTripleFI`. -/
theorem ermakovTripleFI_def (N : ℝ → ℝ) (T : ℝ) :
    ermakovTripleFI N T = fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ![ermakovI0 N z.1 z.2, ermakovHamiltonian N z.1 z.2, ermakovI2 N T z.1 z.2] := by rfl

/-- Pointwise evaluation of `ermakovTripleFI`. -/
@[simp, grind =]
theorem ermakovTripleFI_apply (N : ℝ → ℝ) (T : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ermakovTripleFI N T z =
      ![ermakovI0 N z.1 z.2, ermakovHamiltonian N z.1 z.2, ermakovI2 N T z.1 z.2] := by rfl

private theorem hasFDerivAt_ermakovTripleFI_aux {N : ℝ → ℝ} (T : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (v : EuclideanSpace ℝ (Fin 2))
    (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    ∃ L₀ L₁ L_in : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ermakovI0 N z.1 z.2) L₀ (q, v) ∧
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ermakovHamiltonian N z.1 z.2) L₁ (q, v) ∧
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ermakovI2 N T z.1 z.2) ((2 * T) • L₁ - L_in) (q, v) ∧
      L₀ (0, !₂[-q 1, q 0]) = planarAngularMomentum q v * ‖q‖ ^ 2 ∧
      L₀ (0, q) = 0 ∧ L₀ (q, -v) = 0 ∧
      L₁ (0, q) = inner ℝ q v ∧ L₁ (q, -v) = -2 * ermakovHamiltonian N q v ∧
      L_in (0, q) = ‖q‖ ^ 2 ∧ L_in (q, -v) = 0 := by
  let P := EuclideanSpace ℝ (Fin 2)
  let q₀ : P × P →L[ℝ] ℝ :=
    (@EuclideanSpace.proj (Fin 2) ℝ _ 0).comp (ContinuousLinearMap.fst ℝ P P)
  let q₁ : P × P →L[ℝ] ℝ :=
    (@EuclideanSpace.proj (Fin 2) ℝ _ 1).comp (ContinuousLinearMap.fst ℝ P P)
  let v₀ : P × P →L[ℝ] ℝ :=
    (@EuclideanSpace.proj (Fin 2) ℝ _ 0).comp (ContinuousLinearMap.snd ℝ P P)
  let v₁ : P × P →L[ℝ] ℝ :=
    (@EuclideanSpace.proj (Fin 2) ℝ _ 1).comp (ContinuousLinearMap.snd ℝ P P)
  have hq₀ := q₀.hasFDerivAt (x := (q, v))
  have hq₁ := q₁.hasFDerivAt (x := (q, v))
  have hv₀ := v₀.hasFDerivAt (x := (q, v))
  have hv₁ := v₁.hasFDerivAt (x := (q, v))
  have hL : HasFDerivAt (fun z : P × P ↦ planarAngularMomentum z.1 z.2)
      (v 1 • q₀ + q 0 • v₁ - (v 0 • q₁ + q 1 • v₀)) (q, v) := by
    simp_rw [planarAngularMomentum_apply]
    refine ((hq₀.fun_mul hv₁).sub (hq₁.fun_mul hv₀)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [q₀, q₁, v₀, v₁, smul_eq_mul]; ring
  have hLsq : HasFDerivAt (fun z : P × P ↦ (1 / 2 : ℝ) * planarAngularMomentum z.1 z.2 ^ 2)
      (planarAngularMomentum q v • (v 1 • q₀ + q 0 • v₁ - (v 0 • q₁ + q 1 • v₀))) (q, v) := by
    have hsq : (fun z : P × P ↦ (1 / 2 : ℝ) * planarAngularMomentum z.1 z.2 ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * (planarAngularMomentum z.1 z.2 * planarAngularMomentum z.1 z.2) :=
      funext fun z ↦ by ring
    rw [hsq]
    refine ((hL.fun_mul hL).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [smul_eq_mul]; ring
  have hquot : HasFDerivAt (fun z : P × P ↦ z.1 1 / z.1 0)
      ((-(q 1 / q 0 ^ 2)) • q₀ + (q 0)⁻¹ • q₁) (q, v) := by
    have h := (hq₁.fun_mul ((hasDerivAt_inv hq).comp_hasFDerivAt (q, v) hq₀)).congr_of_eventuallyEq
      (Eventually.of_forall fun z : P × P ↦ div_eq_mul_inv (z.1 1) (z.1 0))
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', EuclideanSpace.coe_proj, Function.comp_apply,
      smul_eq_mul, q₀, q₁]
    field_simp [hq]
  have hF₁ : DifferentiableAt ℝ (fun u : ℝ ↦ (u ^ 2 + 1) * N u) (q 1 / q 0) :=
    ((differentiableAt_id.pow 2).add (differentiableAt_const 1)).mul hN
  have hI0 := (hLsq.fun_add (hF₁.hasDerivAt.comp_hasFDerivAt (q, v) hquot)).congr_of_eventuallyEq
    (Eventually.of_forall fun z : P × P ↦ ermakovI0_apply N z.1 z.2)
  have hkin : HasFDerivAt (fun z : P × P ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      (v 0 • v₀ + v 1 • v₁) (q, v) := by
    have heq : (fun z : P × P ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) * (z.2 0 * z.2 0 + z.2 1 * z.2 1) :=
      funext fun z ↦ by rw [norm_sq_euclideanPlane]; ring
    rw [heq]
    refine (((hv₀.fun_mul hv₀).add (hv₁.fun_mul hv₁)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [v₀, v₁, smul_eq_mul]; ring
  have hpot := (hasGradientAt_ermakovPotential hq hN).hasFDerivAt.comp (q, v)
    (ContinuousLinearMap.fst ℝ P P).hasFDerivAt
  have hH := (hkin.fun_add hpot).congr_of_eventuallyEq
    (Eventually.of_forall fun z : P × P ↦ ermakovHamiltonian_apply N z.1 z.2)
  have hin := ((hq₀.fun_mul hv₀).fun_add (hq₁.fun_mul hv₁)).congr_of_eventuallyEq
    (Eventually.of_forall fun z : P × P ↦ inner_euclideanPlane z.1 z.2)
  have hI2 := ((hH.const_mul (2 * T)).fun_sub hin).congr_of_eventuallyEq
    (Eventually.of_forall fun z : P × P ↦ ermakovI2_apply N T z.1 z.2)
  refine ⟨_, _, _, hI0, hH, hI2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj,
      Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, smul_eq_mul, q₀, q₁, v₀, v₁,
      norm_sq_euclideanPlane, planarAngularMomentum_apply]
    ring
  · simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj,
      PiLp.zero_apply, smul_eq_mul, q₀, q₁, v₀, v₁]
    ring
  · simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj,
      PiLp.neg_apply, smul_eq_mul, q₀, q₁, v₀, v₁]
    have hcancel : -(q 1 / q 0 ^ 2) * q 0 + (q 0)⁻¹ * q 1 = 0 := by field_simp [hq]; ring
    rw [hcancel, mul_zero]; ring
  · simp [v₀, v₁, inner_euclideanPlane, smul_eq_mul]; ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj,
      PiLp.neg_apply, smul_eq_mul, v₀, v₁]
    have heuler : inner ℝ !₂[-(2 * N (q 1 / q 0) + (q 1 / q 0) * deriv N (q 1 / q 0)) / q 0 ^ 3,
        deriv N (q 1 / q 0) / q 0 ^ 3] q = -2 * ermakovPotential N q := by
      rw [← (hasGradientAt_ermakovPotential hq hN).gradient, real_inner_comm]
      linarith [inner_gradient_ermakovPotential (N := N) (mem_ermakovOpenDomain.mpr hq) hN]
    rw [InnerProductSpace.toDual_apply_apply, heuler, ermakovHamiltonian_apply,
      norm_sq_euclideanPlane]
    ring
  · simp [q₀, q₁, v₀, v₁, norm_sq_euclideanPlane, smul_eq_mul]; ring
  · simp [q₀, q₁, v₀, v₁, smul_eq_mul]; ring

/-- Differentiability of `ermakovTripleFI N T` on phase space away from `q 0 = 0`. -/
theorem differentiableAt_ermakovTripleFI {N : ℝ → ℝ} (T : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (v : EuclideanSpace ℝ (Fin 2))
    (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    DifferentiableAt ℝ (ermakovTripleFI N T) (q, v) := by
  obtain ⟨_, _, _, h₀, h₁, h₂, -⟩ := hasFDerivAt_ermakovTripleFI_aux T v hq hN
  rw [ermakovTripleFI_def, differentiableAt_pi]
  intro i; fin_cases i
  · exact h₀.differentiableAt
  · exact h₁.differentiableAt
  · exact h₂.differentiableAt

/-- **Explicit `3 × 3` Jacobian minor determinant of `(I₀, H, I₂)`.**
Along `v₁ = (0, (-Y, X))`, `v₂ = (0, q)`, and `v₃ = (q, -v)`, the `3 × 3` directional-derivative
matrix of `ermakovTripleFI N T` has determinant
`-2 * ‖q‖ ^ 4 * ermakovHamiltonian N q v * planarAngularMomentum q v`. -/
theorem det_fderiv_ermakovTripleFI_minor {N : ℝ → ℝ} (T : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (v : EuclideanSpace ℝ (Fin 2))
    (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0)) :
    let v₁ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, !₂[-q 1, q 0])
    let v₂ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (0, q)
    let v₃ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := (q, -v)
    Matrix.det (Matrix.of fun (i j : Fin 3) ↦
      fderiv ℝ (ermakovTripleFI N T) (q, v) (![v₁, v₂, v₃] j) i) =
      -2 * ‖q‖ ^ 4 * ermakovHamiltonian N q v * planarAngularMomentum q v := by
  intro v₁ v₂ v₃
  obtain ⟨L₀, L₁, L_in, h₀, h₁, h₂, h00, h01, h02, h11, h12, hin1, hin2⟩ :=
    hasFDerivAt_ermakovTripleFI_aux T v hq hN
  have hpi : HasFDerivAt (ermakovTripleFI N T)
      (ContinuousLinearMap.pi ![L₀, L₁, (2 * T) • L₁ - L_in]) (q, v) := by
    rw [ermakovTripleFI_def, hasFDerivAt_pi]
    intro i; fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  rw [hpi.fderiv, Matrix.det_fin_three]
  simp only [Matrix.of_apply, ContinuousLinearMap.pi_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_apply, smul_apply, smul_eq_mul, v₁, v₂, v₃,
    h00, h01, h02, h11, h12, hin1, hin2]
  ring

private lemma isUnit_ermakovTripleFI_minor {N : ℝ → ℝ} (T : ℝ)
    {q v : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0))
    (hH : ermakovHamiltonian N q v ≠ 0) (hL : planarAngularMomentum q v ≠ 0) :
    IsUnit (Matrix.of fun (i j : Fin 3) ↦ fderiv ℝ (ermakovTripleFI N T) (q, v)
      (![(0, !₂[-q 1, q 0]), (0, q), (q, -v)] j) i) := by
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [det_fderiv_ermakovTripleFI_minor T v hq hN]
  have hq2 : 0 < ‖q‖ ^ 2 := by
    rw [norm_sq_euclideanPlane]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hq) (sq_nonneg _)
  have hnq : ‖q‖ ^ 4 ≠ 0 := by
    rw [show ‖q‖ ^ 4 = (‖q‖ ^ 2) ^ 2 by ring]; exact pow_ne_zero 2 hq2.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hnq) hH) hL

/-- **Functional independence (submersivity) of `(I₀, H, I₂)` — superintegrability.** -/
theorem surjective_fderiv_ermakovTripleFI {N : ℝ → ℝ} (T : ℝ)
    {q v : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0))
    (hH : ermakovHamiltonian N q v ≠ 0) (hL : planarAngularMomentum q v ≠ 0) :
    Function.Surjective (fderiv ℝ (ermakovTripleFI N T) (q, v)) := by
  let vecs : Fin 3 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    ![(0, !₂[-q 1, q 0]), (0, q), (q, -v)]
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr
    (isUnit_ermakovTripleFI_minor T hq hN hH hL)
  intro y
  obtain ⟨w, hw⟩ := hsurj y
  refine ⟨∑ j : Fin 3, w j • vecs j, ?_⟩
  ext i; rw [map_sum]
  simp only [Finset.sum_apply, ContinuousLinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  simpa [vecs, Matrix.mulVec, dotProduct, mul_comm] using congrFun hw i

/-- **Linear independence of the phase-space differentials `(dI₀, dH, dI₂)` (`main.tex:324`).** -/
theorem linearIndependent_fderiv_ermakovTripleFI {N : ℝ → ℝ} (T : ℝ)
    {q v : EuclideanSpace ℝ (Fin 2)} (hq : q 0 ≠ 0) (hN : DifferentiableAt ℝ N (q 1 / q 0))
    (hH : ermakovHamiltonian N q v ≠ 0) (hL : planarAngularMomentum q v ≠ 0) :
    LinearIndependent ℝ
      ![fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ermakovI0 N z.1 z.2) (q, v),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ermakovHamiltonian N z.1 z.2) (q, v),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ermakovI2 N T z.1 z.2) (q, v)] := by
  let vecs : Fin 3 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    ![(0, !₂[-q 1, q 0]), (0, q), (q, -v)]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (ermakovTripleFI N T) (q, v) (vecs j) i
  have hrow : LinearIndependent ℝ M.row :=
    Matrix.linearIndependent_row_iff_isUnit.mpr (isUnit_ermakovTripleFI_minor T hq hN hH hL)
  let evalMap : ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) →ₗ[ℝ]
      (Fin 3 → ℝ) :=
    { toFun := fun φ j ↦ φ (vecs j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdiff := differentiableAt_ermakovTripleFI T v hq hN
  have hpi := fderiv_pi fun i ↦ (differentiableAt_pi.mp hdiff) i
  have hcomp : evalMap ∘
      ![fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ermakovI0 N z.1 z.2) (q, v),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ermakovHamiltonian N z.1 z.2) (q, v),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          ermakovI2 N T z.1 z.2) (q, v)] = M.row := by
    ext i j
    simp only [Function.comp_apply, evalMap, LinearMap.coe_mk, AddHom.coe_mk, M, Matrix.row_apply,
      Matrix.of_apply, hpi, ContinuousLinearMap.pi_apply]
    fin_cases i <;> simp [ermakovTripleFI_apply]
  exact LinearIndependent.of_comp evalMap (hcomp.symm ▸ hrow)

/-- **Universal non-emptiness of the regular superintegrable locus.**
For every `N : ℝ → ℝ` differentiable at `0` and every `T : ℝ`, there exists a phase-space state
`z = (q, v)` with `q ∈ ermakovOpenDomain` at which `ermakovTripleFI N T` is a submersion and
`(dI₀, dH, dI₂)` are linearly independent over `ℝ`. -/
theorem exists_surjective_fderiv_ermakovTripleFI {N : ℝ → ℝ}
    (hN : DifferentiableAt ℝ N 0) (T : ℝ) :
    ∃ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      z.1 ∈ ermakovOpenDomain ∧
      Function.Surjective (fderiv ℝ (ermakovTripleFI N T) z) ∧
      LinearIndependent ℝ
        ![fderiv ℝ (fun w ↦ ermakovI0 N w.1 w.2) z,
          fderiv ℝ (fun w ↦ ermakovHamiltonian N w.1 w.2) z,
          fderiv ℝ (fun w ↦ ermakovI2 N T w.1 w.2) z] := by
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hq : q 0 ≠ 0 := one_ne_zero
  have hNq : DifferentiableAt ℝ N (q 1 / q 0) := by simpa [q] using hN
  by_cases hN0 : (1 / 2 : ℝ) + N 0 = 0
  · let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    have hH : ermakovHamiltonian N q v ≠ 0 := by
      rw [ermakovHamiltonian_apply, norm_sq_euclideanPlane, ermakovPotential_apply]
      simp only [q, v, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div]; linarith
    have hL : planarAngularMomentum q v ≠ 0 := by rw [planarAngularMomentum_apply]; norm_num [q, v]
    exact ⟨(q, v), mem_ermakovOpenDomain.mpr hq, surjective_fderiv_ermakovTripleFI T hq hNq hH hL,
      linearIndependent_fderiv_ermakovTripleFI T hq hNq hH hL⟩
  · let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have hH : ermakovHamiltonian N q v ≠ 0 := by
      rw [ermakovHamiltonian_apply, norm_sq_euclideanPlane, ermakovPotential_apply]
      simp only [q, v, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div]
      intro hc; exact hN0 (by linarith)
    have hL : planarAngularMomentum q v ≠ 0 := by rw [planarAngularMomentum_apply]; norm_num [q, v]
    exact ⟨(q, v), mem_ermakovOpenDomain.mpr hq, surjective_fderiv_ermakovTripleFI T hq hNq hH hL,
      linearIndependent_fderiv_ermakovTripleFI T hq hNq hH hL⟩

/-! #### Case 3 Symmetry `\mathbf{A}_3`, Integral `I_3`, Syzygy & Govinder–Leach (1994) -/

/-- Quadratic-in-time homothetic Noether first integral
`I₃(T, q, v) = T ^ 2 H(q, v) - T (X X' + Y Y') + ‖q‖ ^ 2 / 2` (`\label{eq.PNerm3c}`). -/
def ermakovI3 (N : ℝ → ℝ) (T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  T ^ 2 * ermakovHamiltonian N q v - T * inner ℝ q v + ‖q‖ ^ 2 / 2

/-- Unapplied definitional unfolding of `ermakovI3`. -/
theorem ermakovI3_def (N : ℝ → ℝ) :
    ermakovI3 N = fun T q v ↦
      T ^ 2 * ermakovHamiltonian N q v - T * inner ℝ q v + ‖q‖ ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `ermakovI3`. -/
@[simp, grind =]
theorem ermakovI3_apply (N : ℝ → ℝ) (T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    ermakovI3 N T q v = T ^ 2 * ermakovHamiltonian N q v - T * inner ℝ q v + ‖q‖ ^ 2 / 2 := by rfl

/-- `noetherIntegralCase3` with `\psi = 1`, `\Phi = euclidRadialPotential`, `c₃ = 0`,
`\mathcal{C}(T) = T ^ 2 / 2`, and `C(T) = T` equals `ermakovI3` (`\label{eq.PNerm3c}`). -/
theorem noetherIntegralCase3_ermakov (N : ℝ → ℝ) (T : ℝ) (q v : EuclideanSpace ℝ (Fin 2)) :
    noetherIntegralCase3 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) 1
        euclidRadialPotential 0 (fun s ↦ s ^ 2 / 2) (fun s ↦ s) T q
        ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) =
      ermakovI3 N T q v := by
  rw [noetherIntegralCase3_apply, riemannianHamiltonian_ermakovPotential,
    ← euclidRadialHV_eq_mgradient, inner_tangentSpace_vectorSpace, euclidRadialHV_apply,
    deriv_id'', euclidRadialPotential_apply, ermakovI3_apply]
  have h1 : NormedSpace.fromTangentSpace q
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm q) = q :=
    ContinuousLinearEquiv.apply_symm_apply _ q
  have h2 : NormedSpace.fromTangentSpace q
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q).symm v) = v :=
    ContinuousLinearEquiv.apply_symm_apply _ v
  rw [h1, h2]; ring

private theorem noetherIntegralCase3_ermakov_curveVelocity (N : ℝ → ℝ)
    (q : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    noetherIntegralCase3 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) 1
        euclidRadialPotential 0 (fun s ↦ s ^ 2 / 2) (fun s ↦ s) T (q T)
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q T) =
      ermakovI3 N T (q T) (deriv q T) := by
  rw [noetherIntegralCase3_apply, riemannianHamiltonian_ermakovPotential_curveVelocity,
    ← euclidRadialHV_eq_mgradient, inner_tangentSpace_vectorSpace, euclidRadialHV_apply,
    deriv_id'', euclidRadialPotential_apply, ermakovI3_apply]
  have h1 : NormedSpace.fromTangentSpace (q T)
      ((tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (q T)).symm (q T)) = q T :=
    ContinuousLinearEquiv.apply_symm_apply _ (q T)
  have h2 : NormedSpace.fromTangentSpace (q T)
      (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q T) = deriv q T := by
    rw [NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv]
  rw [h1, h2]; ring

/-- **Subsection 4.2 Case 3 point Noether symmetry
(`T ^ 2 \partial_T + T (X \partial_X + Y \partial_Y)`, `f_3 = ‖q‖ ^ 2 / 2`, `\label{eq.PNerm3b}`).**
-/
theorem isPointNoetherSymmetryOn_ermakov_case3 {N : ℝ → ℝ}
    (hN : ∀ q ∈ ermakovOpenDomain, DifferentiableAt ℝ N (q 1 / q 0)) :
    IsPointNoetherSymmetryOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N)
      ermakovOpenDomain (fun T _ ↦ T ^ 2) (fun T q ↦ T • euclidRadialHV q)
      (fun _ q ↦ euclidRadialPotential q) := by
  have h𝒞 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t ↦
    (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv (by ring)
  have hC_ode : ∀ t : ℝ, deriv (deriv (fun s : ℝ ↦ s)) t = -(0 : ℝ) * t := fun t ↦ by
    rw [deriv_id'', deriv_const, neg_zero, zero_mul]
  have hD : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-(0 : ℝ) * t) t := fun t ↦ by
    simpa using hasDerivAt_const t (0 : ℝ)
  have hhom : IsHomotheticFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidRadialPotential) :=
    euclidRadialHV_eq_mgradient ▸ isHomotheticFieldWith_euclidRadialHV
  have hcond : ∀ q ∈ ermakovOpenDomain,
      inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidRadialPotential q)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) q) +
        2 * 1 * ermakovPotential N q = 0 * euclidRadialPotential q + 0 := fun q hq ↦ by
    rw [← euclidRadialHV_eq_mgradient, mul_one, zero_mul, add_zero]
    exact inner_euclidRadialHV_mgradient_ermakovPotential hq (hN q hq)
  have h := isPointNoetherSymmetryOn_case3 contMDiff_euclidRadialPotential hhom hcond
    h𝒞 contDiff_id hC_ode hD
  have hξ : (fun t (_ : EuclideanSpace ℝ (Fin 2)) ↦ 2 * (1 : ℝ) * (t ^ 2 / 2)) =
      fun T _ ↦ T ^ 2 := by ext T _; ring
  have hη : (fun (t : ℝ) q ↦ t • mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidRadialPotential q) =
      fun T q ↦ T • euclidRadialHV q := by ext T q : 2; rw [← euclidRadialHV_eq_mgradient]
  have hf : (fun t q ↦ deriv (fun s : ℝ ↦ s) t * euclidRadialPotential q + 0) =
      fun _ q ↦ euclidRadialPotential q := by ext T q; rw [deriv_id'', one_mul, add_zero]
  rwa [hξ, hη, hf] at h

/-- Conservation of `ermakovI3` along `IsAutonomousConservativeSolOn` via Theorem 1 Case 3
(`\label{eq.PNerm3c}`). -/
theorem hasDerivAt_ermakovI3_of_pointNoether {N : ℝ → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ} {T : ℝ} (hN : ContDiff ℝ 1 N)
    (hsol : IsAutonomousConservativeSolOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (ermakovPotential N) ermakovOpenDomain q J)
    (hJ : IsOpen J) (hT : T ∈ J) :
    HasDerivAt (fun s ↦ ermakovI3 N s (q s) (deriv q s)) 0 T := by
  have h𝒞 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := fun s ↦
    (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by ring)
  have hC_ode : ∀ s : ℝ, deriv (deriv (fun r : ℝ ↦ r)) s = -(0 : ℝ) * s := fun s ↦ by
    rw [deriv_id'', deriv_const, neg_zero, zero_mul]
  have hhom : IsHomotheticFieldWith 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
      (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidRadialPotential) :=
    euclidRadialHV_eq_mgradient ▸ isHomotheticFieldWith_euclidRadialHV
  have hcond : ∀ y ∈ ermakovOpenDomain,
      inner ℝ (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) euclidRadialPotential y)
        (mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ermakovPotential N) y) +
        2 * 1 * ermakovPotential N y = 0 * euclidRadialPotential y + 0 := fun y hy ↦ by
    rw [← euclidRadialHV_eq_mgradient, mul_one, zero_mul, add_zero]
    exact inner_euclidRadialHV_mgradient_ermakovPotential hy
      (hN.differentiable one_ne_zero (y 1 / y 0))
  simpa only [noetherIntegralCase3_ermakov_curveVelocity] using
    hasDerivAt_noetherIntegralCase3_eq_zero_on contMDiff_euclidRadialPotential hhom hcond
      h𝒞 contDiff_id hC_ode hsol isOpen_ermakovOpenDomain hJ
      (contMDiffOn_ermakovPotential hN) hT

/-- Minimal-regularity pointwise conservation `dI₃ / dT = 0` along trajectories of
`ermakovPotential N`. -/
theorem hasDerivAt_ermakovI3 {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hq0 : q T 0 ≠ 0) (hq : DifferentiableAt ℝ q T) (hdq : DifferentiableAt ℝ (deriv q) T)
    (hN : DifferentiableAt ℝ N (q T 1 / q T 0))
    (hode : deriv (deriv q) T = -gradient (ermakovPotential N) (q T)) :
    HasDerivAt (fun s ↦ ermakovI3 N s (q s) (deriv q s)) 0 T := by
  simp_rw [ermakovI3_apply]
  have ht2H : HasDerivAt (fun s ↦ s ^ 2 * ermakovHamiltonian N (q s) (deriv q s))
      (2 * T * ermakovHamiltonian N (q T) (deriv q T)) T :=
    (((hasDerivAt_id' T).pow 2).mul
      (hasDerivAt_ermakovHamiltonian hq0 hq hdq hN hode)).congr_deriv (by ring)
  have hinn : HasDerivAt (fun s ↦ inner ℝ (q s) (deriv q s))
      (deriv q T 0 * deriv q T 0 + q T 0 * deriv (deriv q) T 0 +
        (deriv q T 1 * deriv q T 1 + q T 1 * deriv (deriv q) T 1)) T := by
    rw [funext fun s ↦ inner_euclideanPlane (q s) (deriv q s)]
    exact ((hasDerivAt_coord hq 0).mul (hasDerivAt_coord hdq 0)).add
      ((hasDerivAt_coord hq 1).mul (hasDerivAt_coord hdq 1))
  have hnsq_eq : (fun s ↦ ‖q s‖ ^ 2 / 2) = fun s ↦ (q s 0 ^ 2 + q s 1 ^ 2) / 2 :=
    funext fun s ↦ by rw [norm_sq_euclideanPlane]
  have hnsq : HasDerivAt (fun s ↦ ‖q s‖ ^ 2 / 2)
      (q T 0 * deriv q T 0 + q T 1 * deriv q T 1) T := by
    rw [hnsq_eq]
    exact ((((hasDerivAt_coord hq 0).pow 2).add
      ((hasDerivAt_coord hq 1).pow 2)).div_const 2).congr_deriv (by ring)
  refine ((ht2H.sub ((hasDerivAt_id' T).mul hinn)).add hnsq).congr_deriv ?_
  have hdd0 : deriv (deriv q) T 0 = -gradient (ermakovPotential N) (q T) 0 := by rw [hode]; rfl
  have hdd1 : deriv (deriv q) T 1 = -gradient (ermakovPotential N) (q T) 1 := by rw [hode]; rfl
  have heuler := inner_gradient_ermakovPotential (N := N) (mem_ermakovOpenDomain.mpr hq0) hN
  rw [inner_euclideanPlane] at heuler
  rw [ermakovHamiltonian_apply, norm_sq_euclideanPlane, inner_euclideanPlane, hdd0, hdd1]
  dsimp only
  linear_combination T * heuler

/-- Constancy of `ermakovI3` on order-connected time intervals under minimal pointwise regularity.
-/
theorem ermakovI3_eq_on_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {N : ℝ → ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq0 : ∀ s ∈ J, q s 0 ≠ 0) (hq : ∀ s ∈ J, DifferentiableAt ℝ q s)
    (hdq : ∀ s ∈ J, DifferentiableAt ℝ (deriv q) s)
    (hN : ∀ s ∈ J, DifferentiableAt ℝ N (q s 1 / q s 0))
    (hode : ∀ s ∈ J, deriv (deriv q) s = -gradient (ermakovPotential N) (q s))
    {T T₀ : ℝ} (hT : T ∈ J) (hT₀ : T₀ ∈ J) :
    ermakovI3 N T (q T) (deriv q T) = ermakovI3 N T₀ (q T₀) (deriv q T₀) :=
  eq_of_hasDerivAt_zero_on_ordConnected hJ
    (fun s hs ↦ hasDerivAt_ermakovI3 (hq0 s hs) (hq s hs) (hdq s hs) (hN s hs) (hode s hs)) hT hT₀

/-- **Polynomial syzygy `4 H I₃ = I₂ ^ 2 + 2 I₀` (`\label{eq.PNerm3c}`).** -/
theorem four_mul_ermakovHamiltonian_mul_ermakovI3 {N : ℝ → ℝ} (T : ℝ)
    {q : EuclideanSpace ℝ (Fin 2)} (v : EuclideanSpace ℝ (Fin 2)) (hq : q 0 ≠ 0) :
    4 * ermakovHamiltonian N q v * ermakovI3 N T q v =
      ermakovI2 N T q v ^ 2 + 2 * ermakovI0 N q v := by
  rw [ermakovI3_apply, ermakovI2_apply, ermakovI0_eq_add_norm_sq_mul_ermakovPotential v hq,
    ermakovHamiltonian_apply, norm_sq_euclideanPlane, norm_sq_euclideanPlane,
    inner_euclideanPlane, planarAngularMomentum_apply]
  ring

/-- **Rational expression `I₃ = (I₂ ^ 2 + 2 I₀) / (4 H)` (`\label{eq.PNerm3c}`).** -/
theorem ermakovI3_eq_div {N : ℝ → ℝ} (T : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (v : EuclideanSpace ℝ (Fin 2)) (hq : q 0 ≠ 0) (hH : ermakovHamiltonian N q v ≠ 0) :
    ermakovI3 N T q v =
      (ermakovI2 N T q v ^ 2 + 2 * ermakovI0 N q v) / (4 * ermakovHamiltonian N q v) := by
  have h4H : 4 * ermakovHamiltonian N q v ≠ 0 := mul_ne_zero (by norm_num) hH
  rw [eq_div_iff h4H, mul_comm, four_mul_ermakovHamiltonian_mul_ermakovI3 T v hq]

/-- **Govinder–Leach (1994) comparison (`main.tex:340–343`).**
Under the identifications `I' = 2 I₀`, `J'₁ = 2 H`, `J'₂ = I₂`, and `J'₃ = 2 I₃`, equation (4.18)
`J'₂ ^ 2 + I' = J'₁ J'₃` of Govinder and Leach (1994) holds identically for `q 0 ≠ 0` and is
algebraically equivalent to `4 H I₃ = I₂ ^ 2 + 2 I₀`. -/
theorem govinderLeach_syzygy {N : ℝ → ℝ} (T : ℝ) {q : EuclideanSpace ℝ (Fin 2)}
    (v : EuclideanSpace ℝ (Fin 2)) (hq : q 0 ≠ 0) :
    let I' := 2 * ermakovI0 N q v
    let J'₁ := 2 * ermakovHamiltonian N q v
    let J'₂ := ermakovI2 N T q v
    let J'₃ := 2 * ermakovI3 N T q v
    (J'₂ ^ 2 + I' = J'₁ * J'₃ ↔
      4 * ermakovHamiltonian N q v * ermakovI3 N T q v =
        ermakovI2 N T q v ^ 2 + 2 * ermakovI0 N q v) ∧
    J'₂ ^ 2 + I' = J'₁ * J'₃ := by
  intro I' J'₁ J'₂ J'₃
  have hiff : J'₂ ^ 2 + I' = J'₁ * J'₃ ↔
      4 * ermakovHamiltonian N q v * ermakovI3 N T q v =
        ermakovI2 N T q v ^ 2 + 2 * ermakovI0 N q v := by
    dsimp [I', J'₁, J'₂, J'₃]; constructor <;> intro h <;> linarith
  exact ⟨hiff, hiff.mpr (four_mul_ermakovHamiltonian_mul_ermakovI3 T v hq)⟩

end

end Papers.arxiv_2109_06276
