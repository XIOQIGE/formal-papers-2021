module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Dynamics.PlanarPolynomial.PoincareCompactification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2101_05532.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Poincaré Sphere, Charts, Equator Equilibria, and Normal-Form Dynamics

Formalization of Section 6 and Appendix B (``, ``, ``,
`\eqref{mmopt1}`, `\eqref{mmopt2}`, and Remark lines 1032–1039) of Eilertsen, Roussel, Schnell,
and Walcher (`arXiv:2101.05532` v1, `openMM1.tex`).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.sDotPoly`, `cDotPoly`, `quadField`, `eval_charPoly_two`.
* `Papers.arxiv_2101_05532.poincareSphere`, `equatorP1`, `equatorP2`, `equatorP3`,
  `centralProj`, `liftUpperHemisphere`, `projChartU1`, `liftChartU1`, `projChartU2`, `liftChartU2`,
  `IsSphereStableOn`, `IsSphereAsymptoticallyStableOn`, `ReactionRates.sphereField`.
* `Papers.arxiv_2101_05532.ReactionRates.poincareU1Field`, `poincareU2Field`,
  `printedPoincareU2Field`, `mmopt2_printed_ne_actual`,
  `hasDerivWithinAt_centralProj_of_sphereField`, `hasDerivWithinAt_liftUpperHemisphere_of_field`,
  `hasDerivWithinAt_projChartU1_of_sphereField`, `hasDerivWithinAt_liftChartU1_of_poincareU1`,
  `hasDerivWithinAt_projChartU2_of_sphereField`, `hasDerivWithinAt_liftChartU2_of_poincareU2`.

## Source correspondence

* `openMM1.tex` §6 (lines 685–708) and Appendix B (``, lines 910–1008):
  `sDotPoly`, `cDotPoly`, `quadField`, `eval_charPoly_two`, `quadField_invariant_lines`,
  `poincareSphere`, `equatorP1`, `equatorP2`, `equatorP3`, `sphereField`,
  `poincareU1Field`, `poincareU2Field`.

## Formalization Notes

* Appendix B, eq. `\eqref{mmopt2}` (`openMM1.tex` line 1004): printed `-k₁(x₁ + x₁²)` and
  `+(k_{-1} + k₂ + k₁ e_T) x₁ x₃` instead of `+k₁(x₁ + x₁²)` and `+(k_{-1} + k₂ - k₁ e_T) x₁ x₃`;
  see `mmopt2_printed_ne_actual`.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix Metric MvPolynomial Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 1. Bivariate Polynomial Representation and Homogeneous Quadratic Part -/

namespace ReactionRates

/-- Bivariate polynomial representing $\dot{s}(s, c)$ with `X 0 = s` and `X 1 = c`. -/
noncomputable def sDotPoly (r : ReactionRates) : MvPolynomial (Fin 2) ℝ :=
  C r.k0 - C r.k1 * (C r.eT - X 1) * X 0 + C r.km1 * X 1
theorem sDotPoly_def (r : ReactionRates) :
    r.sDotPoly = C r.k0 - C r.k1 * (C r.eT - X 1) * X 0 + C r.km1 * X 1 := by rfl
@[simp, grind =] theorem eval_sDotPoly (r : ReactionRates) (s c : ℝ) :
    eval ![s, c] r.sDotPoly = r.sDot s c := by simp [sDotPoly_def, sDot_apply]

/-- Bivariate polynomial representing $\dot{c}(s, c)$ with `X 0 = s` and `X 1 = c`. -/
noncomputable def cDotPoly (r : ReactionRates) : MvPolynomial (Fin 2) ℝ :=
  C r.k1 * (C r.eT - X 1) * X 0 - C (r.km1 + r.k2) * X 1
theorem cDotPoly_def (r : ReactionRates) :
    r.cDotPoly = C r.k1 * (C r.eT - X 1) * X 0 - C (r.km1 + r.k2) * X 1 := by rfl
@[simp, grind =] theorem eval_cDotPoly (r : ReactionRates) (s c : ℝ) :
    eval ![s, c] r.cDotPoly = r.cDot s c := by simp [cDotPoly_def, cDot_apply]

/-- Evaluation of `(sDotPoly, cDotPoly)` reproduces `ReactionRates.field`. -/
theorem field_eq_eval_poly (r : ReactionRates) (x : ℝ × ℝ) :
    r.field x = (eval ![x.1, x.2] r.sDotPoly, eval ![x.1, x.2] r.cDotPoly) := by simp [field_apply]

private lemma td_quad_term (a b : ℝ) :
    (C a * (C b - X 1) * X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by
    have h0 : (C b - X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    have h1 : (C a * (C b - X 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp [h0])
    simp [h1])

private lemma td_CX_le_two (a : ℝ) (i : Fin 2) :
    (C a * X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by simp)

/-- Total degree of `sDotPoly` is at most $2$. -/
theorem totalDegree_sDotPoly_le (r : ReactionRates) : r.sDotPoly.totalDegree ≤ 2 := by
  rw [sDotPoly_def]
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le (by simp) (td_quad_term r.k1 r.eT)))
    (td_CX_le_two r.km1 1))

/-- Total degree of `cDotPoly` is at most $2$. -/
theorem totalDegree_cDotPoly_le (r : ReactionRates) : r.cDotPoly.totalDegree ≤ 2 := by
  rw [cDotPoly_def]
  exact (totalDegree_sub _ _).trans
    (max_le (td_quad_term r.k1 r.eT) (td_CX_le_two (r.km1 + r.k2) 1))

private lemma hc2_split {P : MvPolynomial (Fin 2) ℝ} {a b c d : ℝ}
    (hP : P = (C a + C b * X 0 + C c * X 1) + C d * X 0 * X 1) :
    homogeneousComponent 2 P = C d * X 0 * X 1 := by
  have h1 : (C a + C b * X 0 + C c * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree < 2 := by
    have h0 : (C a + C b * X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
    exact ((totalDegree_add _ _).trans (max_le h0 ((totalDegree_mul _ _).trans (by simp)))).trans_lt
      (by norm_num)
  have h2 : (C d * X 0 * X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 := by
    simpa [Nat.add_assoc] using ((isHomogeneous_C (Fin 2) d).mul
      (isHomogeneous_X ℝ (0 : Fin 2))).mul (isHomogeneous_X ℝ (1 : Fin 2))
  rw [hP, map_add, homogeneousComponent_eq_zero 2 _ h1, zero_add, homogeneousComponent_of_mem h2]
  simp

/-- Homogeneous quadratic component of `sDotPoly`: $k_1 s c$. -/
theorem homogeneousComponent_two_sDotPoly (r : ReactionRates) :
    homogeneousComponent 2 r.sDotPoly = C r.k1 * X 0 * X 1 :=
  hc2_split (a := r.k0) (b := -(r.k1 * r.eT)) (c := r.km1) (d := r.k1)
    (by rw [sDotPoly_def]; simp only [map_neg, map_mul]; ring)

/-- Homogeneous quadratic component of `cDotPoly`: $-k_1 s c$. -/
theorem homogeneousComponent_two_cDotPoly (r : ReactionRates) :
    homogeneousComponent 2 r.cDotPoly = C (-r.k1) * X 0 * X 1 :=
  hc2_split (a := 0) (b := r.k1 * r.eT) (c := -(r.km1 + r.k2)) (d := -r.k1)
    (by rw [cDotPoly_def]; simp only [map_zero, map_neg, map_mul, map_add]; ring)

/-- Homogeneous quadratic vector field `(k₁ c s, -k₁ c s)` of \eqref{mmo}. -/
def quadField (r : ReactionRates) (x : ℝ × ℝ) : ℝ × ℝ :=
  (r.k1 * x.2 * x.1, -r.k1 * x.2 * x.1)
theorem quadField_def (r : ReactionRates) :
    r.quadField = fun x ↦ (r.k1 * x.2 * x.1, -r.k1 * x.2 * x.1) := by rfl
@[simp, grind =] theorem quadField_apply (r : ReactionRates) (s c : ℝ) :
    r.quadField (s, c) = (r.k1 * c * s, -r.k1 * c * s) := by rfl

/-- Evaluation of the degree-2 Poincaré characteristic polynomial
$\mathcal{F}(s, c) = s Q_2(s, c) - c P_2(s, c) = -k_1 s c (s + c)$. -/
theorem eval_charPoly_two (r : ReactionRates) (s c : ℝ) :
    eval ![s, c] (charPoly 2 r.sDotPoly r.cDotPoly) = -r.k1 * s * c * (s + c) := by
  rw [eval_charPoly, homogeneousComponent_two_sDotPoly, homogeneousComponent_two_cDotPoly]
  simp only [map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Invariant lines $\mathbb{R}\cdot(1, 0)$, $\mathbb{R}\cdot(0, 1)$, and $\mathbb{R}\cdot(1, -1)$
for `quadField` (Section 6, lines 699–707). -/
theorem quadField_invariant_lines (r : ReactionRates) :
    (∀ t : ℝ, r.quadField (t, 0) = (0, 0)) ∧ (∀ t : ℝ, r.quadField (0, t) = (0, 0)) ∧
    (∀ t : ℝ, r.quadField (t, -t) = (-r.k1 * t ^ 2) • (1, -1)) ∧
    (r.k1 ≠ 0 → ∀ s c : ℝ,
      eval ![s, c] (charPoly 2 r.sDotPoly r.cDotPoly) = 0 ↔ c = 0 ∨ s = 0 ∨ s + c = 0) := by
  refine ⟨fun t ↦ by simp, fun t ↦ by simp, fun t ↦ ?_, fun hk1 s c ↦ ?_⟩
  · ext <;> simp only [quadField_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  · rw [eval_charPoly_two]; constructor
    · intro h
      have hp : s * c * (s + c) = 0 :=
        (mul_eq_zero.mp (by linarith : (-r.k1) * (s * c * (s + c)) = 0)).resolve_left
          (neg_ne_zero.mpr hk1)
      rcases mul_eq_zero.mp hp with hsc | hsum
      · exact (mul_eq_zero.mp hsc).elim (Or.inr ∘ Or.inl) Or.inl
      · exact Or.inr (Or.inr hsum)
    · rintro (rfl | rfl | hsum) <;> [ring; ring; simp [hsum]]

end ReactionRates

/-! ### 2. Poincaré Sphere $S^2$, Charts $U_1$ and $U_2$, and Global Compactified Field -/

/-- The unit Poincaré sphere $S^2 = \{X \in \mathbb{R}^3 \mid \|X\| = 1\}$. -/
noncomputable def poincareSphere : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
theorem poincareSphere_def :
    poincareSphere = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by rfl
@[simp, grind =] theorem mem_poincareSphere_iff {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ poincareSphere ↔ X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 = 1 := by
  rw [poincareSphere_def, EuclideanSpace.sphere_zero_eq 1 zero_le_one, mem_ofPred_eq,
    Fin.sum_univ_three, one_pow]
theorem isCompact_poincareSphere : IsCompact poincareSphere := isCompact_sphere 0 1

/-- Lyapunov stability of `X₀` restricted to trajectories starting in `Ω` for `F`. -/
def IsSphereStableOn (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (X₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  X₀ ∈ Ω ∧ F X₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
    (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ Ω → ‖γ 0 - X₀‖ < δ →
    ∀ t ≥ 0, ‖γ t - X₀‖ < ε
theorem isSphereStableOn_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (X₀ : EuclideanSpace ℝ (Fin 3)) :
    IsSphereStableOn F Ω X₀ = (X₀ ∈ Ω ∧ F X₀ = 0 ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) →
        γ 0 ∈ Ω → ‖γ 0 - X₀‖ < δ → ∀ t ≥ 0, ‖γ t - X₀‖ < ε) := by rfl

/-- Local asymptotic stability of `X₀` restricted to trajectories starting in `Ω` for `F`. -/
def IsSphereAsymptoticallyStableOn (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (X₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsSphereStableOn F Ω X₀ ∧ ∃ δ > 0, ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
    (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ Ω → ‖γ 0 - X₀‖ < δ → Tendsto γ atTop (𝓝 X₀)
theorem isSphereAsymptoticallyStableOn_def
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (X₀ : EuclideanSpace ℝ (Fin 3)) :
    IsSphereAsymptoticallyStableOn F Ω X₀ = (IsSphereStableOn F Ω X₀ ∧ ∃ δ > 0,
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t : ℝ, HasDerivAt γ (F (γ t)) t) →
        γ 0 ∈ Ω → ‖γ 0 - X₀‖ < δ → Tendsto γ atTop (𝓝 X₀)) := by rfl

theorem not_isLyapunovStable_of_not_isSphereStableOn
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hX : X₀ ∈ Ω) (hF : F X₀ = 0) (hnot : ¬ IsSphereStableOn F Ω X₀) :
    ¬ ODE.IsLyapunovStable F X₀ := fun hstab ↦ hnot ⟨hX, hF, fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hstab.2 ε hε
  exact ⟨δ, hδ, fun γ hγ _ h0 t ht ↦ h t ht γ
    ⟨ht, rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ (hγ s).hasDerivWithinAt⟩ h0 t ⟨ht, le_rfl⟩⟩⟩

private lemma fin3_ext {X Y : EuclideanSpace ℝ (Fin 3)}
    (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) (h2 : X 2 = Y 2) : X = Y := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

/-- Equatorial point $P_1 = (1, 0, 0)$ corresponding to ray $\mathbb{R}_+ \cdot (1, 0)$. -/
noncomputable def equatorP1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
theorem equatorP1_def : equatorP1 = WithLp.toLp 2 ![1, 0, 0] := by rfl
@[simp, grind =] theorem equatorP1_zero : equatorP1 0 = 1 := by rfl
@[simp, grind =] theorem equatorP1_one : equatorP1 1 = 0 := by rfl
@[simp, grind =] theorem equatorP1_two : equatorP1 2 = 0 := by rfl
theorem equatorP1_mem_poincareSphere : equatorP1 ∈ poincareSphere := by
  rw [mem_poincareSphere_iff]; simp

/-- Equatorial point $P_2 = (0, 1, 0)$ corresponding to ray $\mathbb{R}_+ \cdot (0, 1)$. -/
noncomputable def equatorP2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
theorem equatorP2_def : equatorP2 = WithLp.toLp 2 ![0, 1, 0] := by rfl
@[simp, grind =] theorem equatorP2_zero : equatorP2 0 = 0 := by rfl
@[simp, grind =] theorem equatorP2_one : equatorP2 1 = 1 := by rfl
@[simp, grind =] theorem equatorP2_two : equatorP2 2 = 0 := by rfl
theorem equatorP2_mem_poincareSphere : equatorP2 ∈ poincareSphere := by
  rw [mem_poincareSphere_iff]; simp

/-- Equatorial point $P_3 = \frac{1}{\sqrt{2}}(1, -1, 0)$ corresponding to ray
$\mathbb{R}_+ \cdot (1, -1)$. -/
noncomputable def equatorP3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]
theorem equatorP3_def :
    equatorP3 = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0] := by rfl
@[simp, grind =] theorem equatorP3_zero : equatorP3 0 = 1 / Real.sqrt 2 := by rfl
@[simp, grind =] theorem equatorP3_one : equatorP3 1 = -(1 / Real.sqrt 2) := by rfl
@[simp, grind =] theorem equatorP3_two : equatorP3 2 = 0 := by rfl
theorem equatorP3_mem_poincareSphere : equatorP3 ∈ poincareSphere := by
  rw [mem_poincareSphere_iff]
  simp only [equatorP3_zero, equatorP3_one, equatorP3_two, neg_sq, div_pow, one_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma one_add_sq_pos (a b : ℝ) : 0 < 1 + a ^ 2 + b ^ 2 := by positivity
private lemma sqrt_den_pos (a b : ℝ) : 0 < Real.sqrt (1 + a ^ 2 + b ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_pos a b)

private noncomputable def e3CLE : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
      map_add' := fun _ _ ↦ fin3_ext rfl rfl rfl
      map_smul' := fun _ _ ↦ fin3_ext rfl rfl rfl }
    { toFun := fun X ↦ (X 0, X 1, X 2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun ⟨_, _, _⟩ ↦ rfl) (fun _ ↦ fin3_ext rfl rfl rfl)

private lemma contDiff_e3_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ} (h0 : ContDiff ℝ ⊤ f₀) (h1 : ContDiff ℝ ⊤ f₁)
    (h2 : ContDiff ℝ ⊤ f₂) :
    ContDiff ℝ ⊤ (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x] : E → EuclideanSpace ℝ (Fin 3)) := by
  have hEq : (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) = fun x ↦ e3CLE (f₀ x, f₁ x, f₂ x) :=
    funext fun _ ↦ fin3_ext rfl rfl rfl
  rw [hEq]; exact e3CLE.contDiff.comp (h0.prodMk (h1.prodMk h2))

private lemma contDiff_e3_coord (i : Fin 3) :
    ContDiff ℝ ⊤ (fun X : EuclideanSpace ℝ (Fin 3) ↦ X i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

private lemma contDiff_sqrt_den :
    ContDiff ℝ ⊤ (fun u : ℝ × ℝ ↦ Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2)) :=
  (contDiff_const.add (contDiff_fst.pow 2) |>.add (contDiff_snd.pow 2)).sqrt
    fun u ↦ (one_add_sq_pos u.1 u.2).ne'

private lemma div_sqrt_sphere (a b : ℝ) :
    let d := Real.sqrt (1 + a ^ 2 + b ^ 2); (a / d) ^ 2 + (b / d) ^ 2 + (1 / d) ^ 2 = 1 := by
  intro d; have h := one_add_sq_pos a b
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt h.le, one_pow]; field_simp [h.ne']; ring

private lemma sqrt_inv_of_sphere {x y z : ℝ} (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hz : 0 < z) :
    Real.sqrt (1 + (x / z) ^ 2 + (y / z) ^ 2) = z⁻¹ := by
  have hsq : 1 + (x / z) ^ 2 + (y / z) ^ 2 = z⁻¹ ^ 2 := by field_simp [hz.ne']; linarith
  rw [hsq, Real.sqrt_sq (inv_pos.mpr hz).le]

private lemma sqrt_one_add_sq_scale {a c : ℝ} (hc : 0 < c) :
    Real.sqrt (1 + a ^ 2 + c ^ 2) = c * Real.sqrt (1 + (1 / c) ^ 2 + (a / c) ^ 2) := by
  have hsq : 1 + a ^ 2 + c ^ 2 = c ^ 2 * (1 + (1 / c) ^ 2 + (a / c) ^ 2) := by
    field_simp [hc.ne']; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

/-- Central projection $(X_1 / X_3, X_2 / X_3)$ from the upper/lower hemisphere to the plane. -/
noncomputable def centralProj (X : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (X 0 / X 2, X 1 / X 2)
theorem centralProj_def (X : EuclideanSpace ℝ (Fin 3)) :
    centralProj X = (X 0 / X 2, X 1 / X 2) := by rfl
@[simp, grind =] theorem centralProj_fst (X : EuclideanSpace ℝ (Fin 3)) :
    (centralProj X).1 = X 0 / X 2 := by rfl
@[simp, grind =] theorem centralProj_snd (X : EuclideanSpace ℝ (Fin 3)) :
    (centralProj X).2 = X 1 / X 2 := by rfl

/-- Inverse central projection lifting `(s, c) ∈ ℝ × ℝ` to `poincareSphere ∩ {X | 0 < X 2}`. -/
noncomputable def liftUpperHemisphere (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let d := Real.sqrt (1 + x.1 ^ 2 + x.2 ^ 2); WithLp.toLp 2 ![x.1 / d, x.2 / d, 1 / d]
theorem liftUpperHemisphere_def (x : ℝ × ℝ) : liftUpperHemisphere x = WithLp.toLp 2
    ![x.1 / Real.sqrt (1 + x.1 ^ 2 + x.2 ^ 2), x.2 / Real.sqrt (1 + x.1 ^ 2 + x.2 ^ 2),
      1 / Real.sqrt (1 + x.1 ^ 2 + x.2 ^ 2)] := by rfl
@[simp, grind =] theorem liftUpperHemisphere_zero (x : ℝ × ℝ) :
    liftUpperHemisphere x 0 = x.1 / Real.sqrt (1 + x.1 ^ 2 + x.2 ^ 2) := by rfl
@[simp, grind =] theorem liftUpperHemisphere_one (x : ℝ × ℝ) :
    liftUpperHemisphere x 1 = x.2 / Real.sqrt (1 + x.1 ^ 2 + x.2 ^ 2) := by rfl
@[simp, grind =] theorem liftUpperHemisphere_two (x : ℝ × ℝ) :
    liftUpperHemisphere x 2 = 1 / Real.sqrt (1 + x.1 ^ 2 + x.2 ^ 2) := by rfl
theorem liftUpperHemisphere_mem_poincareSphere (x : ℝ × ℝ) :
    liftUpperHemisphere x ∈ poincareSphere := mem_poincareSphere_iff.mpr (div_sqrt_sphere x.1 x.2)
theorem liftUpperHemisphere_two_pos (x : ℝ × ℝ) : 0 < liftUpperHemisphere x 2 :=
  div_pos one_pos (sqrt_den_pos x.1 x.2)
@[simp] theorem centralProj_liftUpperHemisphere (x : ℝ × ℝ) :
    centralProj (liftUpperHemisphere x) = x := by
  have hd := (sqrt_den_pos x.1 x.2).ne'; ext <;> simp [hd]
theorem liftUpperHemisphere_centralProj {X : EuclideanSpace ℝ (Fin 3)}
    (hS : X ∈ poincareSphere) (hpos : 0 < X 2) : liftUpperHemisphere (centralProj X) = X := by
  have hrt := sqrt_inv_of_sphere (mem_poincareSphere_iff.mp hS) hpos
  refine fin3_ext ?_ ?_ ?_ <;> simp [hrt, hpos.ne']
theorem contDiff_liftUpperHemisphere : ContDiff ℝ ⊤ liftUpperHemisphere :=
  let hd := contDiff_sqrt_den; let hne := fun u : ℝ × ℝ ↦ (sqrt_den_pos u.1 u.2).ne'
  contDiff_e3_mk (contDiff_fst.div hd hne) (contDiff_snd.div hd hne) (contDiff_const.div hd hne)

/-- Chart $U_1$ coordinate projection $(X_2 / X_1, X_3 / X_1)$ on $\{X \mid X_1 \neq 0\}$. -/
noncomputable def projChartU1 (X : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (X 1 / X 0, X 2 / X 0)
theorem projChartU1_def (X : EuclideanSpace ℝ (Fin 3)) :
    projChartU1 X = (X 1 / X 0, X 2 / X 0) := by rfl
@[simp, grind =] theorem projChartU1_fst (X : EuclideanSpace ℝ (Fin 3)) :
    (projChartU1 X).1 = X 1 / X 0 := by rfl
@[simp, grind =] theorem projChartU1_snd (X : EuclideanSpace ℝ (Fin 3)) :
    (projChartU1 X).2 = X 2 / X 0 := by rfl

/-- Inverse chart $U_1$ map lifting `(x₂, x₃) ∈ ℝ × ℝ` to `poincareSphere ∩ {X | 0 < X 0}`. -/
noncomputable def liftChartU1 (u : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let d := Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2); WithLp.toLp 2 ![1 / d, u.1 / d, u.2 / d]
theorem liftChartU1_def (u : ℝ × ℝ) : liftChartU1 u = WithLp.toLp 2
    ![1 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2), u.1 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2),
      u.2 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2)] := by rfl
@[simp, grind =] theorem liftChartU1_zero (u : ℝ × ℝ) :
    liftChartU1 u 0 = 1 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2) := by rfl
@[simp, grind =] theorem liftChartU1_one (u : ℝ × ℝ) :
    liftChartU1 u 1 = u.1 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2) := by rfl
@[simp, grind =] theorem liftChartU1_two (u : ℝ × ℝ) :
    liftChartU1 u 2 = u.2 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2) := by rfl
theorem liftChartU1_mem_poincareSphere (u : ℝ × ℝ) : liftChartU1 u ∈ poincareSphere := by
  rw [mem_poincareSphere_iff]; simpa only [liftChartU1_zero, liftChartU1_one, liftChartU1_two]
    using by linarith [div_sqrt_sphere u.1 u.2]
theorem liftChartU1_zero_pos (u : ℝ × ℝ) : 0 < liftChartU1 u 0 :=
  div_pos one_pos (sqrt_den_pos u.1 u.2)
@[simp] theorem projChartU1_liftChartU1 (u : ℝ × ℝ) : projChartU1 (liftChartU1 u) = u := by
  have hd := (sqrt_den_pos u.1 u.2).ne'; ext <;> simp [hd]
theorem liftChartU1_projChartU1 {X : EuclideanSpace ℝ (Fin 3)}
    (hS : X ∈ poincareSphere) (hpos : 0 < X 0) : liftChartU1 (projChartU1 X) = X := by
  have h1 := mem_poincareSphere_iff.mp hS
  have hrt := sqrt_inv_of_sphere (show X 1 ^ 2 + X 2 ^ 2 + X 0 ^ 2 = 1 by linarith) hpos
  refine fin3_ext ?_ ?_ ?_ <;> simp [hrt, hpos.ne']
@[simp] theorem liftChartU1_zero_eq_equatorP1 : liftChartU1 (0, 0) = equatorP1 :=
  fin3_ext (by simp) (by simp) (by simp)
@[simp] theorem liftChartU1_neg_one_eq_equatorP3 : liftChartU1 (-1, 0) = equatorP3 :=
  fin3_ext (by simp [one_add_one_eq_two]) (by simp [one_add_one_eq_two, neg_div]) (by simp)
theorem contDiff_liftChartU1 : ContDiff ℝ ⊤ liftChartU1 :=
  let hd := contDiff_sqrt_den; let hne := fun u : ℝ × ℝ ↦ (sqrt_den_pos u.1 u.2).ne'
  contDiff_e3_mk (contDiff_const.div hd hne) (contDiff_fst.div hd hne) (contDiff_snd.div hd hne)

/-- Chart $U_2$ coordinate projection $(X_1 / X_2, X_3 / X_2)$ on $\{X \mid X_2 \neq 0\}$. -/
noncomputable def projChartU2 (X : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (X 0 / X 1, X 2 / X 1)
theorem projChartU2_def (X : EuclideanSpace ℝ (Fin 3)) :
    projChartU2 X = (X 0 / X 1, X 2 / X 1) := by rfl
@[simp, grind =] theorem projChartU2_fst (X : EuclideanSpace ℝ (Fin 3)) :
    (projChartU2 X).1 = X 0 / X 1 := by rfl
@[simp, grind =] theorem projChartU2_snd (X : EuclideanSpace ℝ (Fin 3)) :
    (projChartU2 X).2 = X 2 / X 1 := by rfl

/-- Inverse chart $U_2$ map lifting `(x₁, x₃) ∈ ℝ × ℝ` to `poincareSphere ∩ {X | 0 < X 1}`. -/
noncomputable def liftChartU2 (u : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let d := Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2); WithLp.toLp 2 ![u.1 / d, 1 / d, u.2 / d]
theorem liftChartU2_def (u : ℝ × ℝ) : liftChartU2 u = WithLp.toLp 2
    ![u.1 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2), 1 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2),
      u.2 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2)] := by rfl
@[simp, grind =] theorem liftChartU2_zero (u : ℝ × ℝ) :
    liftChartU2 u 0 = u.1 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2) := by rfl
@[simp, grind =] theorem liftChartU2_one (u : ℝ × ℝ) :
    liftChartU2 u 1 = 1 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2) := by rfl
@[simp, grind =] theorem liftChartU2_two (u : ℝ × ℝ) :
    liftChartU2 u 2 = u.2 / Real.sqrt (1 + u.1 ^ 2 + u.2 ^ 2) := by rfl
theorem liftChartU2_mem_poincareSphere (u : ℝ × ℝ) : liftChartU2 u ∈ poincareSphere := by
  rw [mem_poincareSphere_iff]; simpa only [liftChartU2_zero, liftChartU2_one, liftChartU2_two]
    using by linarith [div_sqrt_sphere u.1 u.2]
theorem liftChartU2_one_pos (u : ℝ × ℝ) : 0 < liftChartU2 u 1 :=
  div_pos one_pos (sqrt_den_pos u.1 u.2)
@[simp] theorem projChartU2_liftChartU2 (u : ℝ × ℝ) : projChartU2 (liftChartU2 u) = u := by
  have hd := (sqrt_den_pos u.1 u.2).ne'; ext <;> simp [hd]
theorem liftChartU2_projChartU2 {X : EuclideanSpace ℝ (Fin 3)}
    (hS : X ∈ poincareSphere) (hpos : 0 < X 1) : liftChartU2 (projChartU2 X) = X := by
  have h1 := mem_poincareSphere_iff.mp hS
  have hrt := sqrt_inv_of_sphere (show X 0 ^ 2 + X 2 ^ 2 + X 1 ^ 2 = 1 by linarith) hpos
  refine fin3_ext ?_ ?_ ?_ <;> simp [hrt, hpos.ne']
@[simp] theorem liftChartU2_zero_eq_equatorP2 : liftChartU2 (0, 0) = equatorP2 :=
  fin3_ext (by simp) (by simp) (by simp)
@[simp] theorem liftChartU2_neg_one_eq_neg_equatorP3 : liftChartU2 (-1, 0) = -equatorP3 :=
  fin3_ext (by simp [one_add_one_eq_two, neg_div]) (by simp [one_add_one_eq_two]) (by simp)
theorem contDiff_liftChartU2 : ContDiff ℝ ⊤ liftChartU2 :=
  let hd := contDiff_sqrt_den; let hne := fun u : ℝ × ℝ ↦ (sqrt_den_pos u.1 u.2).ne'
  contDiff_e3_mk (contDiff_fst.div hd hne) (contDiff_const.div hd hne) (contDiff_snd.div hd hne)

theorem projChartU1_liftUpperHemisphere {s c : ℝ} (hs : s ≠ 0) :
    projChartU1 (liftUpperHemisphere (s, c)) = (c / s, 1 / s) := by
  have hd := (sqrt_den_pos s c).ne'; ext <;> simp <;> field_simp [hd, hs]

theorem liftChartU1_eq_liftUpperHemisphere {x2 x3 : ℝ} (hx3 : 0 < x3) :
    liftChartU1 (x2, x3) = liftUpperHemisphere (1 / x3, x2 / x3) := by
  have hrt := sqrt_one_add_sq_scale (a := x2) hx3
  have hne := (sqrt_den_pos (1 / x3) (x2 / x3)).ne'
  refine fin3_ext ?_ ?_ ?_ <;> simp only [liftChartU1_zero, liftChartU1_one, liftChartU1_two,
    liftUpperHemisphere_zero, liftUpperHemisphere_one, liftUpperHemisphere_two, hrt] <;>
    field_simp [hx3.ne', hne]

theorem projChartU2_liftUpperHemisphere {s c : ℝ} (hc : c ≠ 0) :
    projChartU2 (liftUpperHemisphere (s, c)) = (s / c, 1 / c) := by
  have hd := (sqrt_den_pos s c).ne'; ext <;> simp <;> field_simp [hd, hc]

theorem liftChartU2_eq_liftUpperHemisphere {x1 x3 : ℝ} (hx3 : 0 < x3) :
    liftChartU2 (x1, x3) = liftUpperHemisphere (x1 / x3, 1 / x3) := by
  have hrt : Real.sqrt (1 + x1 ^ 2 + x3 ^ 2) =
      x3 * Real.sqrt (1 + (x1 / x3) ^ 2 + (1 / x3) ^ 2) := by
    rw [sqrt_one_add_sq_scale hx3, add_right_comm 1]
  have hne := (sqrt_den_pos (x1 / x3) (1 / x3)).ne'
  refine fin3_ext ?_ ?_ ?_ <;> simp only [liftChartU2_zero, liftChartU2_one, liftChartU2_two,
    liftUpperHemisphere_zero, liftUpperHemisphere_one, liftUpperHemisphere_two, hrt] <;>
    field_simp [hx3.ne', hne]

namespace ReactionRates

/-- Degree-2 homogenization $g_1(X_1, X_2, X_3)$ of `sDot` on $\mathbb{R}^3$. -/
def homogSDot (r : ReactionRates) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  r.k0 * X 2 ^ 2 - r.k1 * r.eT * X 0 * X 2 + r.k1 * X 0 * X 1 + r.km1 * X 1 * X 2
theorem homogSDot_def (r : ReactionRates) : r.homogSDot = fun X ↦
    r.k0 * X 2 ^ 2 - r.k1 * r.eT * X 0 * X 2 + r.k1 * X 0 * X 1 + r.km1 * X 1 * X 2 := by rfl
@[simp, grind =] theorem homogSDot_apply (r : ReactionRates) (X : EuclideanSpace ℝ (Fin 3)) :
    r.homogSDot X =
      r.k0 * X 2 ^ 2 - r.k1 * r.eT * X 0 * X 2 + r.k1 * X 0 * X 1 + r.km1 * X 1 * X 2 := by rfl

/-- Degree-2 homogenization $g_2(X_1, X_2, X_3)$ of `cDot` on $\mathbb{R}^3$. -/
def homogCDot (r : ReactionRates) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  r.k1 * r.eT * X 0 * X 2 - r.k1 * X 0 * X 1 - (r.km1 + r.k2) * X 1 * X 2
theorem homogCDot_def (r : ReactionRates) : r.homogCDot = fun X ↦
    r.k1 * r.eT * X 0 * X 2 - r.k1 * X 0 * X 1 - (r.km1 + r.k2) * X 1 * X 2 := by rfl
@[simp, grind =] theorem homogCDot_apply (r : ReactionRates) (X : EuclideanSpace ℝ (Fin 3)) :
    r.homogCDot X =
      r.k1 * r.eT * X 0 * X 2 - r.k1 * X 0 * X 1 - (r.km1 + r.k2) * X 1 * X 2 := by rfl

theorem homogSDot_div_sq (r : ReactionRates) {X : EuclideanSpace ℝ (Fin 3)} (hX : X 2 ≠ 0) :
    r.homogSDot X = X 2 ^ 2 * r.sDot (X 0 / X 2) (X 1 / X 2) := by
  simp only [homogSDot_apply, sDot_apply]; field_simp [hX]; ring

theorem homogCDot_div_sq (r : ReactionRates) {X : EuclideanSpace ℝ (Fin 3)} (hX : X 2 ≠ 0) :
    r.homogCDot X = X 2 ^ 2 * r.cDot (X 0 / X 2) (X 1 / X 2) := by
  simp only [homogCDot_apply, cDot_apply]; field_simp [hX]

/-- Global smooth Poincaré-compactified vector field on $\mathbb{R}^3$ given by
$\|X\|^2 (g_1(X), g_2(X), 0) - \langle X, (g_1(X), g_2(X), 0) \rangle X$. -/
noncomputable def sphereField (r : ReactionRates) (X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let g1 := r.homogSDot X; let g2 := r.homogCDot X
  let n2 := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2; let dot := X 0 * g1 + X 1 * g2
  WithLp.toLp 2 ![n2 * g1 - dot * X 0, n2 * g2 - dot * X 1, -dot * X 2]
theorem sphereField_def (r : ReactionRates) (X : EuclideanSpace ℝ (Fin 3)) : r.sphereField X =
    WithLp.toLp 2 ![(X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * r.homogSDot X -
        (X 0 * r.homogSDot X + X 1 * r.homogCDot X) * X 0,
      (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * r.homogCDot X -
        (X 0 * r.homogSDot X + X 1 * r.homogCDot X) * X 1,
      -(X 0 * r.homogSDot X + X 1 * r.homogCDot X) * X 2] := by rfl
@[simp, grind =] theorem sphereField_apply_zero (r : ReactionRates)
    (X : EuclideanSpace ℝ (Fin 3)) :
    r.sphereField X 0 = (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * r.homogSDot X -
      (X 0 * r.homogSDot X + X 1 * r.homogCDot X) * X 0 := by rfl
@[simp, grind =] theorem sphereField_apply_one (r : ReactionRates)
    (X : EuclideanSpace ℝ (Fin 3)) :
    r.sphereField X 1 = (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) * r.homogCDot X -
      (X 0 * r.homogSDot X + X 1 * r.homogCDot X) * X 1 := by rfl
@[simp, grind =] theorem sphereField_apply_two (r : ReactionRates)
    (X : EuclideanSpace ℝ (Fin 3)) :
    r.sphereField X 2 = -(X 0 * r.homogSDot X + X 1 * r.homogCDot X) * X 2 := by rfl

private lemma contDiff_homogSDot (r : ReactionRates) : ContDiff ℝ ⊤ r.homogSDot := by
  have c0 := contDiff_e3_coord 0; have c1 := contDiff_e3_coord 1; have c2 := contDiff_e3_coord 2
  simpa only [homogSDot_def] using (((contDiff_const.mul (c2.pow 2)).sub
    ((contDiff_const.mul c0).mul c2)).add ((contDiff_const.mul c0).mul c1)).add
    ((contDiff_const.mul c1).mul c2)

private lemma contDiff_homogCDot (r : ReactionRates) : ContDiff ℝ ⊤ r.homogCDot := by
  have c0 := contDiff_e3_coord 0; have c1 := contDiff_e3_coord 1; have c2 := contDiff_e3_coord 2
  simpa only [homogCDot_def] using (((contDiff_const.mul c0).mul c2).sub
    ((contDiff_const.mul c0).mul c1)).sub ((contDiff_const.mul c1).mul c2)

/-- Smoothness (`ContDiff ℝ ⊤`) of `sphereField` on all of $\mathbb{R}^3$. -/
theorem contDiff_sphereField (r : ReactionRates) : ContDiff ℝ ⊤ r.sphereField := by
  have c0 := contDiff_e3_coord 0; have c1 := contDiff_e3_coord 1; have c2 := contDiff_e3_coord 2
  have hg1 := r.contDiff_homogSDot; have hg2 := r.contDiff_homogCDot
  have hn2 := ((c0.pow 2).add (c1.pow 2)).add (c2.pow 2); have hdot := (c0.mul hg1).add (c1.mul hg2)
  have h := funext r.sphereField_def; rw [h]
  exact contDiff_e3_mk ((hn2.mul hg1).sub (hdot.mul c0)) ((hn2.mul hg2).sub (hdot.mul c1))
    (hdot.neg.mul c2)

theorem locallyLipschitzOn_sphereField (r : ReactionRates) :
    LocallyLipschitzOn univ r.sphereField := fun _ _ ↦
  let ⟨K, U, hU, hLip⟩ :=
    (r.contDiff_sphereField.of_le (by simp)).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hLip⟩

/-- `sphereField` is everywhere orthogonal to the radial vector $X$. -/
theorem inner_sphereField_self (r : ReactionRates) (X : EuclideanSpace ℝ (Fin 3)) :
    ⟪X, r.sphereField X⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, sphereField_apply_zero, sphereField_apply_one,
    sphereField_apply_two]; ring

/-- Antipodal symmetry of `sphereField`: $F(-X) = F(X)$. -/
theorem sphereField_neg (r : ReactionRates) (X : EuclideanSpace ℝ (Fin 3)) :
    r.sphereField (-X) = r.sphereField X :=
  fin3_ext (by simp; ring) (by simp; ring) (by simp; ring)

/-- Equatorial vanishing of the third component: $X_3 = 0 \implies F_3(X) = 0$. -/
theorem sphereField_equator_two (r : ReactionRates) {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X 2 = 0) : r.sphereField X 2 = 0 := by simp [hX]

private lemma norm_sq_const_of_ortho {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ f : ℝ → E} {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (f t) t) (horth : ∀ t ∈ I, ⟪γ t, f t⟫ = 0) :
    ∀ t ∈ I, ‖γ t‖ = ‖γ t₀‖ := fun t ht ↦ by
  have hle : ∀ a b, a ≤ b → Icc a b ⊆ I → ‖γ b‖ ^ 2 = ‖γ a‖ ^ 2 := fun a b hab hsub ↦ by
    have hc : ContinuousOn (fun u ↦ ‖γ u‖ ^ 2) (Icc a b) :=
      (ContinuousOn.norm fun u hu ↦ (hγ u (hsub hu)).continuousAt.continuousWithinAt).pow 2
    have hd : ∀ s ∈ Ico a b, HasDerivWithinAt (fun u ↦ ‖γ u‖ ^ 2) 0 (Ici s) s := fun s hs ↦ by
      simpa [horth s (hsub (Ico_subset_Icc_self hs))] using
        ODE.hasDerivWithinAt_norm_sq (hγ s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt
    have h1 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hc hd
      (fun _ _ ↦ by simp) ⟨hab, le_rfl⟩
    have h2 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hc.neg
      (fun s hs ↦ (hd s hs).neg) (fun _ _ ↦ by simp) ⟨hab, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Pi.neg_apply, neg_le_neg_iff] at h1 h2
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| (le_total t₀ t).elim
    (fun h ↦ hle t₀ t h (hI.ordConnected.out ht₀ ht))
    (fun h ↦ (hle t t₀ h (hI.ordConnected.out ht ht₀)).symm)

/-- Any solution of `sphereField` preserves Euclidean norm (hence remains on `poincareSphere`). -/
theorem norm_eq_of_hasDerivAt_sphereField (r : ReactionRates) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {I : Set ℝ} (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hγ : ∀ t ∈ I, HasDerivAt γ (r.sphereField (γ t)) t) :
    ∀ t ∈ I, ‖γ t‖ = ‖γ t₀‖ :=
  norm_sq_const_of_ortho hI ht₀ hγ fun t _ ↦ r.inner_sphereField_self (γ t)

private lemma lipschitzOnWith_closedBall_of_contDiff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) (x₀ : E) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall x₀ R) := by
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨0, fun x hx ↦ absurd (mem_closedBall.mp hx) (not_le_of_gt (hR.trans_le dist_nonneg))⟩
  · obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn
      ((hf.continuous_fderiv one_ne_zero).norm).continuousOn
    exact ⟨⟨max C 0, le_max_right _ _⟩, (convex_closedBall x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hf.differentiable one_ne_zero x) fun x hx ↦
      ((le_abs_self _).trans (hC x hx)).trans (le_max_left _ _)⟩

private lemma exists_sphereFlow_cut (r : ReactionRates) (R : ℝ) (hR : 0 < R) :
    ∃ (K : ℝ≥0) (vCut : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      LipschitzWith K vCut ∧
      (∀ X, ‖X‖ ≤ R → vCut X = r.sphereField X) ∧ (∀ X, ⟪X, vCut X⟫ = 0) := by
  obtain ⟨K, hLip⟩ := lipschitzOnWith_closedBall_of_contDiff
    (r.contDiff_sphereField.of_le (by simp)) 0 R
  let vCut := r.sphereField ∘ TauCeti.centeredRadialRetraction 0 R
  refine ⟨K * 2, vCut, hLip.comp_centeredRadialRetraction hR.le, fun X hXR ↦
    congrArg r.sphereField
      (TauCeti.centeredRadialRetraction_of_mem_closedBall (by rwa [mem_closedBall_zero_iff])),
    fun X ↦ ?_⟩
  by_cases hX : X = 0
  · simp [hX]
  · have hs : 0 < min 1 (R / ‖X‖) := lt_min one_pos (div_pos hR (norm_pos_iff.mpr hX))
    have h := r.inner_sphereField_self (min 1 (R / ‖X‖) • X)
    rw [real_inner_smul_left] at h
    simpa only [vCut, Function.comp_apply, TauCeti.centeredRadialRetraction_zero,
      TauCeti.radialRetraction_def] using (mul_eq_zero.mp h).resolve_left hs.ne'

/-- **Global existence and uniqueness on all of $\mathbb{R}$ for `sphereField`**. -/
theorem existsUnique_globalSolution_sphereField (r : ReactionRates)
    (X₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = X₀ ∧ (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) ∧
      (∀ t : ℝ, ‖γ t‖ = ‖X₀‖) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin 3),
        δ 0 = X₀ → (∀ t : ℝ, HasDerivAt δ (r.sphereField (δ t)) t) → δ = γ := by
  obtain ⟨_, vCut, hvLip, hv_eq, hv_orth⟩ := r.exists_sphereFlow_cut (‖X₀‖ + 1) (by positivity)
  let γ := ODE.globalSolution vCut hvLip X₀
  have hγ0 : γ 0 = X₀ := ODE.globalSolution_zero vCut hvLip X₀
  have hγd := ODE.hasDerivAt_globalSolution vCut hvLip X₀
  have hnorm : ∀ t : ℝ, ‖γ t‖ = ‖X₀‖ := fun t ↦ by
    simpa [hγ0] using norm_sq_const_of_ortho convex_univ (mem_univ 0) (fun s _ ↦ hγd s)
      (fun s _ ↦ hv_orth (γ s)) t (mem_univ t)
  refine ⟨γ, hγ0, fun t ↦ (hv_eq (γ t) (by rw [hnorm t]; linarith)) ▸ hγd t, hnorm,
    fun δ hδ0 hδd ↦ ?_⟩
  have hδn : ∀ t : ℝ, ‖δ t‖ = ‖X₀‖ := fun t ↦ by
    simpa [hδ0] using r.norm_eq_of_hasDerivAt_sphereField convex_univ (mem_univ 0)
      (fun s _ ↦ hδd s) t (mem_univ t)
  rw [ODE.eq_globalSolution vCut hvLip (γ := δ)
    (fun t ↦ (hv_eq (δ t) (by rw [hδn t]; linarith)) ▸ hδd t), hδ0]

private lemma scalar_exp_sign_preserve {J : Set ℝ} (hJc : J.OrdConnected) {g P : ℝ → ℝ}
    (hg : ContinuousOn g J) (hP : ∀ u ∈ J, HasDerivWithinAt P (g u * P u) J u)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    (P s = 0 → P t = 0) ∧ (0 < P s → 0 < P t) ∧ (P s < 0 → P t < 0) := by
  have heq : P t = Real.exp (∫ u in s..t, g u) * P s :=
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hJc hg
      (fun u hu ↦ by simpa [smul_eq_mul] using hP u hu) hs ht
  have hexp : 0 < Real.exp (∫ u in s..t, g u) := Real.exp_pos _
  exact ⟨fun h ↦ by simp [heq, h], fun h ↦ heq ▸ mul_pos hexp h,
    fun h ↦ heq ▸ mul_neg_of_pos_of_neg hexp h⟩

/-- Equatorial and hemispherical invariance for `sphereField`. -/
theorem sphereField_sol_equator_sign (r : ReactionRates) {J : Set ℝ} (hJc : J.OrdConnected)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (r.sphereField (γ t)) J t) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) :
    (γ s 2 = 0 → γ t 2 = 0) ∧ (0 < γ s 2 → 0 < γ t 2) ∧ (γ s 2 < 0 → γ t 2 < 0) := by
  let g : ℝ → ℝ := fun u ↦ -(γ u 0 * r.homogSDot (γ u) + γ u 1 * r.homogCDot (γ u))
  have hcγ : ContinuousOn γ J := fun u hu ↦ (hγ u hu).continuousWithinAt
  have hg : ContinuousOn g J :=
    ((((contDiff_e3_coord 0).continuous.comp_continuousOn hcγ).mul
      (r.contDiff_homogSDot.continuous.comp_continuousOn hcγ)).add
      (((contDiff_e3_coord 1).continuous.comp_continuousOn hcγ).mul
        (r.contDiff_homogCDot.continuous.comp_continuousOn hcγ))).neg
  have hP : ∀ u ∈ J, HasDerivWithinAt (fun v ↦ γ v 2) (g u * γ u 2) J u := fun u hu ↦
    ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hγ u hu)).congr_deriv (by simp [g, sphereField_apply_two])
  exact scalar_exp_sign_preserve hJc hg hP hs ht

/-- Time-reversal antipodal symmetry of solutions of `sphereField`: $\gamma$ is a solution iff
$t \mapsto -\gamma(-t)$ is a solution. -/
theorem sphereField_sol_neg_rev (r : ReactionRates) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (t : ℝ) :
    HasDerivAt (fun s ↦ -γ (-s)) (r.sphereField (-γ (-t))) t ↔
      HasDerivAt γ (r.sphereField (γ (-t))) (-t) := by
  rw [r.sphereField_neg (γ (-t))]; constructor
  · intro h
    have h0 : HasDerivAt (fun s ↦ -γ (-s)) (r.sphereField (γ (-t))) (-(-t)) := by simpa using h
    exact ((h0.scomp (-t) (hasDerivAt_neg (-t))).neg.congr_of_eventuallyEq
      (.of_forall fun _ ↦ by simp)).congr_deriv (by simp)
  · intro h; exact ((h.scomp t (hasDerivAt_neg t)).neg).congr_deriv (by simp)

private lemma sphereField_antiDiag_eq_zero (r : ReactionRates) (a : ℝ) (ha : a ^ 2 = 1 / 2) :
    r.sphereField (WithLp.toLp 2 ![a, -a, 0]) = 0 := by
  refine fin3_ext ?_ ?_ ?_ <;>
    simp only [sphereField_apply_zero, sphereField_apply_one, sphereField_apply_two,
      homogSDot_apply, homogCDot_apply, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] <;> ring_nf <;> simp [ha]

/-- Under $k_1 \neq 0$, the stationary points of `sphereField` on the equator
$S^2 \cap \{X_3 = 0\}$ are precisely $\pm P_1, \pm P_2, \pm P_3$. -/
theorem sphereField_equator_equilibria_iff (r : ReactionRates) (hk1 : r.k1 ≠ 0)
    {X : EuclideanSpace ℝ (Fin 3)} (hS : X ∈ poincareSphere) (h2 : X 2 = 0) :
    r.sphereField X = 0 ↔
      X = equatorP1 ∨ X = -equatorP1 ∨ X = equatorP2 ∨ X = -equatorP2 ∨
      X = equatorP3 ∨ X = -equatorP3 := by
  rw [mem_poincareSphere_iff, h2] at hS; have hn2 : X 0 ^ 2 + X 1 ^ 2 = 1 := by linarith
  constructor
  · intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp only [sphereField_apply_zero, homogSDot_apply, homogCDot_apply, h2, PiLp.zero_apply] at h0'
    have hx0 : r.k1 * X 0 * X 1 ^ 2 * (X 0 + X 1) = 0 := by linear_combination h0'
    have hprod : X 0 * X 1 * (X 0 + X 1) = 0 := by
      by_cases hx1 : X 1 = 0; · simp [hx1]
      · exact (mul_eq_zero.mp (by linear_combination hx0 :
          r.k1 * X 1 * (X 0 * X 1 * (X 0 + X 1)) = 0)).resolve_left (mul_ne_zero hk1 hx1)
    rcases mul_eq_zero.mp hprod with h01 | hsum
    · rcases mul_eq_zero.mp h01 with hX0 | hX1
      · rcases sq_eq_one_iff.mp (by rw [hX0] at hn2; linarith : X 1 ^ 2 = 1) with h | h <;>
          [exact Or.inr (Or.inr (Or.inl (fin3_ext (by simp [hX0]) (by simp [h]) (by simp [h2]))));
           exact Or.inr (Or.inr (Or.inr (Or.inl
             (fin3_ext (by simp [hX0]) (by simp [h]) (by simp [h2])))))]
      · rcases sq_eq_one_iff.mp (by rw [hX1] at hn2; linarith : X 0 ^ 2 = 1) with h | h <;>
          [exact Or.inl (fin3_ext (by simp [h]) (by simp [hX1]) (by simp [h2]));
           exact Or.inr (Or.inl (fin3_ext (by simp [h]) (by simp [hX1]) (by simp [h2])))]
    · have hX1 : X 1 = -X 0 := by linarith
      have hrt : X 0 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hn2' : X 0 ^ 2 + X 0 ^ 2 = 1 := by simpa [hX1, neg_sq] using hn2
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrt with hp | hn <;>
        [exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (fin3_ext (by simp [hp]) (by simp [hX1, hp]) (by simp [h2]))))));
         exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (fin3_ext (by simp [hn]) (by simp [hX1, hn]) (by simp [h2]))))))]
  · have h2sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact fin3_ext (by simp) (by simp) (by simp)
    · exact fin3_ext (by simp) (by simp) (by simp)
    · exact fin3_ext (by simp) (by simp) (by simp)
    · exact fin3_ext (by simp) (by simp) (by simp)
    · simpa [equatorP3_def] using r.sphereField_antiDiag_eq_zero (1 / Real.sqrt 2) h2sq
    · rw [r.sphereField_neg]
      simpa [equatorP3_def] using r.sphereField_antiDiag_eq_zero (1 / Real.sqrt 2) h2sq

end ReactionRates

private lemma tendsto_e3_coords {ι : Type*} {l : Filter ι} {γ : ι → EuclideanSpace ℝ (Fin 3)}
    {X : EuclideanSpace ℝ (Fin 3)} (h0 : Tendsto (fun t ↦ γ t 0) l (𝓝 (X 0)))
    (h1 : Tendsto (fun t ↦ γ t 1) l (𝓝 (X 1))) (h2 : Tendsto (fun t ↦ γ t 2) l (𝓝 (X 2))) :
    Tendsto γ l (𝓝 X) := by
  have hp : Tendsto (fun t ↦ (γ t 0, γ t 1, γ t 2)) l (𝓝 (X 0, X 1, X 2)) := by
    rw [nhds_prod_eq, nhds_prod_eq]; exact h0.prodMk (h1.prodMk h2)
  simpa only [Function.comp_def, show ∀ Y : EuclideanSpace ℝ (Fin 3),
    e3CLE (Y 0, Y 1, Y 2) = Y from fun _ ↦ fin3_ext rfl rfl rfl] using
    (e3CLE.continuous.tendsto _).comp hp

private lemma tendsto_lift_dir {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {sgn q : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (ha : Tendsto (fun t ↦ sgn * a t) l atTop)
    (hba : Tendsto (fun t ↦ b t / a t) l (𝓝 q)) :
    Tendsto (fun t ↦ a t / Real.sqrt (1 + a t ^ 2 + b t ^ 2)) l
      (𝓝 (sgn / Real.sqrt (1 + q ^ 2))) ∧
    Tendsto (fun t ↦ b t / Real.sqrt (1 + a t ^ 2 + b t ^ 2)) l
      (𝓝 (sgn * q / Real.sqrt (1 + q ^ 2))) ∧
    Tendsto (fun t ↦ 1 / Real.sqrt (1 + a t ^ 2 + b t ^ 2)) l (𝓝 0) := by
  have hinv_a : Tendsto (fun t ↦ (a t)⁻¹) l (𝓝 0) := by
    have h0 := (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp ha) (a := sgn))
    rw [mul_zero] at h0
    exact h0.congr' (.of_forall fun t ↦ by rcases hsgn with rfl | rfl <;> simp)
  have hrad : Tendsto (fun t ↦ (a t)⁻¹ ^ 2 + 1 + (b t / a t) ^ 2) l (𝓝 (1 + q ^ 2)) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add] using
      ((hinv_a.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))).add (hba.pow 2)
  have hden := (Real.continuous_sqrt.tendsto (1 + q ^ 2)).comp hrad
  have hpos_q : 0 < Real.sqrt (1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have ha_ne : ∀ᶠ t in l, a t ≠ 0 :=
    (ha.eventually_gt_atTop 0).mono fun t ht h0 ↦ by simp [h0] at ht
  have ha0 : Tendsto (fun t ↦ a t / Real.sqrt (1 + a t ^ 2 + b t ^ 2)) l
      (𝓝 (sgn / Real.sqrt (1 + q ^ 2))) := by
    have hdiv : Tendsto (fun t ↦ sgn * (Real.sqrt ((a t)⁻¹ ^ 2 + 1 + (b t / a t) ^ 2))⁻¹) l
        (𝓝 (sgn / Real.sqrt (1 + q ^ 2))) := by
      simpa only [Function.comp_def, div_eq_mul_inv] using
        tendsto_const_nhds.mul (hden.inv₀ hpos_q.ne')
    refine hdiv.congr' ((ha.eventually_gt_atTop 0).mono fun t ht ↦ ?_)
    dsimp only
    have hne : a t ≠ 0 := fun h0 ↦ by simp [h0] at ht
    have hsq : 1 + a t ^ 2 + b t ^ 2 = a t ^ 2 * ((a t)⁻¹ ^ 2 + 1 + (b t / a t) ^ 2) := by
      field_simp [hne]
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rcases hsgn with rfl | rfl
    · rw [abs_of_pos (by linarith), div_mul_eq_div_div, div_self hne]; ring
    · rw [abs_of_neg (by linarith), div_mul_eq_div_div, div_neg, div_self hne]; ring
  refine ⟨ha0, ?_, ?_⟩
  · have h : Tendsto (fun t ↦ b t / Real.sqrt (1 + a t ^ 2 + b t ^ 2)) l
        (𝓝 (q * (sgn / Real.sqrt (1 + q ^ 2)))) :=
      (hba.mul ha0).congr' (ha_ne.mono fun t hne ↦ by dsimp only; field_simp [hne])
    rwa [show q * (sgn / Real.sqrt (1 + q ^ 2)) = sgn * q / Real.sqrt (1 + q ^ 2) by ring] at h
  · have h : Tendsto (fun t ↦ 1 / Real.sqrt (1 + a t ^ 2 + b t ^ 2)) l
        (𝓝 (0 * (sgn / Real.sqrt (1 + q ^ 2)))) :=
      (hinv_a.mul ha0).congr' (ha_ne.mono fun t hne ↦ by dsimp only; field_simp [hne])
    rwa [zero_mul] at h

/-- Planar limit criterion for convergence to $P_1 = (1, 0, 0)$ on `poincareSphere`. -/
theorem tendsto_liftUpperHemisphere_equatorP1_of {ι : Type*} {l : Filter ι} {s c : ι → ℝ}
    (hs : Tendsto s l atTop) (hcs : Tendsto (fun t ↦ c t / s t) l (𝓝 0)) :
    Tendsto (fun t ↦ liftUpperHemisphere (s t, c t)) l (𝓝 equatorP1) := by
  obtain ⟨h0, h1, h2⟩ := tendsto_lift_dir (sgn := 1) (Or.inl rfl) (by simpa using hs) hcs
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
    div_one, mul_zero] at h0 h1 h2
  exact tendsto_e3_coords h0 h1 h2

/-- Planar limit criterion for convergence to $P_2 = (0, 1, 0)$ on `poincareSphere`. -/
theorem tendsto_liftUpperHemisphere_equatorP2_of {ι : Type*} {l : Filter ι} {s c : ι → ℝ}
    (hc : Tendsto c l atTop) (hsc : Tendsto (fun t ↦ s t / c t) l (𝓝 0)) :
    Tendsto (fun t ↦ liftUpperHemisphere (s t, c t)) l (𝓝 equatorP2) := by
  obtain ⟨h1, h0, h2⟩ := tendsto_lift_dir (sgn := 1) (Or.inl rfl) (by simpa using hc) hsc
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
    div_one, mul_zero] at h0 h1 h2
  have hsw : ∀ t, 1 + c t ^ 2 + s t ^ 2 = 1 + s t ^ 2 + c t ^ 2 := fun t ↦ by ring
  exact tendsto_e3_coords (by simpa only [liftUpperHemisphere_zero, hsw, equatorP2_zero] using h0)
    (by simpa only [liftUpperHemisphere_one, hsw, equatorP2_one] using h1)
    (by simpa only [liftUpperHemisphere_two, hsw, equatorP2_two] using h2)

/-- Planar blowup criterion for convergence to $-P_3 = \frac{1}{\sqrt{2}}(-1, 1, 0)$ on
`poincareSphere`. -/
theorem tendsto_liftUpperHemisphere_neg_equatorP3_of {ι : Type*} {l : Filter ι} {s c : ι → ℝ}
    (hs : Tendsto s l atBot) (hcs : Tendsto (fun t ↦ c t / s t) l (𝓝 (-1))) :
    Tendsto (fun t ↦ liftUpperHemisphere (s t, c t)) l (𝓝 (-equatorP3)) := by
  obtain ⟨h0, h1, h2⟩ := tendsto_lift_dir (sgn := -1) (Or.inr rfl)
    ((tendsto_neg_atBot_atTop.comp hs).congr fun t ↦ by simp) hcs
  simp only [neg_sq, one_pow, one_add_one_eq_two, neg_mul, one_mul, neg_neg] at h0 h1
  exact tendsto_e3_coords (by simpa [neg_div] using h0) (by simpa using h1) (by simpa using h2)

/-! ### 3. Poincaré Chart Systems `\eqref{mmopt1}`, `\eqref{mmopt2}`, and Conjugacy -/

namespace ReactionRates

/-- Poincaré transform of \eqref{mmo} in chart $U_1$ (`x = (x₂, x₃)`, eq. \eqref{mmopt1}). -/
def poincareU1Field (r : ReactionRates) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-r.k1 * x.1 + r.k1 * r.eT * x.2 - r.k1 * x.1 ^ 2 +
      (r.k1 * r.eT - r.km1 - r.k2) * x.1 * x.2 - r.km1 * x.1 ^ 2 * x.2 - r.k0 * x.1 * x.2 ^ 2,
   -x.2 * (r.k1 * x.1 - r.k1 * r.eT * x.2 + r.km1 * x.1 * x.2 + r.k0 * x.2 ^ 2))
theorem poincareU1Field_def (r : ReactionRates) (x : ℝ × ℝ) : r.poincareU1Field x =
    (-r.k1 * x.1 + r.k1 * r.eT * x.2 - r.k1 * x.1 ^ 2 +
        (r.k1 * r.eT - r.km1 - r.k2) * x.1 * x.2 - r.km1 * x.1 ^ 2 * x.2 - r.k0 * x.1 * x.2 ^ 2,
     -x.2 * (r.k1 * x.1 - r.k1 * r.eT * x.2 + r.km1 * x.1 * x.2 + r.k0 * x.2 ^ 2)) := by rfl
@[simp, grind =] theorem poincareU1Field_fst (r : ReactionRates) (x : ℝ × ℝ) :
    (r.poincareU1Field x).1 = -r.k1 * x.1 + r.k1 * r.eT * x.2 - r.k1 * x.1 ^ 2 +
      (r.k1 * r.eT - r.km1 - r.k2) * x.1 * x.2 - r.km1 * x.1 ^ 2 * x.2 -
      r.k0 * x.1 * x.2 ^ 2 := by rfl
@[simp, grind =] theorem poincareU1Field_snd (r : ReactionRates) (x : ℝ × ℝ) :
    (r.poincareU1Field x).2 =
      -x.2 * (r.k1 * x.1 - r.k1 * r.eT * x.2 + r.km1 * x.1 * x.2 + r.k0 * x.2 ^ 2) := by rfl

/-- Exact agreement between `poincareU1Field` and `MvPolynomial.poincareChartU1 2`. -/
theorem poincareU1Field_eq_eval_poincareChartU1 (r : ReactionRates) (x : ℝ × ℝ) :
    r.poincareU1Field x =
      (eval ![x.1, x.2] (poincareChartU1 2 r.sDotPoly r.cDotPoly).1,
       eval ![x.1, x.2] (poincareChartU1 2 r.sDotPoly r.cDotPoly).2) := by
  by_cases hx2 : x.2 = 0
  · rcases x with ⟨x2, x3⟩; dsimp only at hx2; subst hx2
    rw [eval_poincareChartU1_fst_at_inf, eval_poincareChartU1_snd_at_inf,
      homogeneousComponent_two_sDotPoly, homogeneousComponent_two_cDotPoly]
    ext
    · simp; ring
    · simp
  · rw [poincareChartU1_fst, poincareChartU1_snd]
    simp only [map_sub, map_neg, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_homogU1_of_totalDegree_le r.totalDegree_sDotPoly_le x.1 hx2,
      eval_homogU1_of_totalDegree_le r.totalDegree_cDotPoly_le x.1 hx2,
      eval_sDotPoly, eval_cDotPoly, sDot_apply, cDot_apply]
    ext <;> [rw [poincareU1Field_fst]; rw [poincareU1Field_snd]] <;> field_simp [hx2] <;> ring

/-- True Poincaré transform of \eqref{mmo} in chart $U_2$ (`x = (x₁, x₃)`), derived from
$-x_1 g_2 + x_2 g_1$ and $-x_3 g_2$ at $x_2 = 1$ (correcting sign typos in \eqref{mmopt2}). -/
def poincareU2Field (r : ReactionRates) (x : ℝ × ℝ) : ℝ × ℝ :=
  (r.k1 * (x.1 + x.1 ^ 2) + r.km1 * x.2 + (r.km1 + r.k2 - r.k1 * r.eT) * x.1 * x.2 +
      r.k0 * x.2 ^ 2 - r.k1 * r.eT * x.1 ^ 2 * x.2,
   -x.2 * (r.k1 * r.eT * x.1 * x.2 - r.k1 * x.1 - (r.km1 + r.k2) * x.2))
theorem poincareU2Field_def (r : ReactionRates) (x : ℝ × ℝ) : r.poincareU2Field x =
    (r.k1 * (x.1 + x.1 ^ 2) + r.km1 * x.2 + (r.km1 + r.k2 - r.k1 * r.eT) * x.1 * x.2 +
        r.k0 * x.2 ^ 2 - r.k1 * r.eT * x.1 ^ 2 * x.2,
     -x.2 * (r.k1 * r.eT * x.1 * x.2 - r.k1 * x.1 - (r.km1 + r.k2) * x.2)) := by rfl
@[simp, grind =] theorem poincareU2Field_fst (r : ReactionRates) (x : ℝ × ℝ) :
    (r.poincareU2Field x).1 = r.k1 * (x.1 + x.1 ^ 2) + r.km1 * x.2 +
      (r.km1 + r.k2 - r.k1 * r.eT) * x.1 * x.2 + r.k0 * x.2 ^ 2 -
      r.k1 * r.eT * x.1 ^ 2 * x.2 := by rfl
@[simp, grind =] theorem poincareU2Field_snd (r : ReactionRates) (x : ℝ × ℝ) :
    (r.poincareU2Field x).2 =
      -x.2 * (r.k1 * r.eT * x.1 * x.2 - r.k1 * x.1 - (r.km1 + r.k2) * x.2) := by rfl

/-- Exact agreement between `poincareU2Field` and `MvPolynomial.poincareChartU2 2`. -/
theorem poincareU2Field_eq_eval_poincareChartU2 (r : ReactionRates) (x : ℝ × ℝ) :
    r.poincareU2Field x =
      (eval ![x.1, x.2] (poincareChartU2 2 r.sDotPoly r.cDotPoly).1,
       eval ![x.1, x.2] (poincareChartU2 2 r.sDotPoly r.cDotPoly).2) := by
  by_cases hx2 : x.2 = 0
  · rcases x with ⟨x1, x3⟩; dsimp only at hx2; subst hx2
    rw [eval_poincareChartU2_fst_at_inf, eval_poincareChartU2_snd_at_inf,
      homogeneousComponent_two_sDotPoly, homogeneousComponent_two_cDotPoly]
    ext
    · simp; ring
    · simp
  · rw [poincareChartU2_fst, poincareChartU2_snd]
    simp only [map_sub, map_neg, map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      eval_homogU2_of_totalDegree_le r.totalDegree_sDotPoly_le x.1 hx2,
      eval_homogU2_of_totalDegree_le r.totalDegree_cDotPoly_le x.1 hx2,
      eval_sDotPoly, eval_cDotPoly, sDot_apply, cDot_apply]
    ext <;> [rw [poincareU2Field_fst]; rw [poincareU2Field_snd]] <;> field_simp [hx2]; ring

/-- Printed formula for `\eqref{mmopt2}` in `openMM1.tex` line 1004. -/
def printedPoincareU2Field (r : ReactionRates) (x : ℝ × ℝ) : ℝ × ℝ :=
  (-r.k1 * (x.1 + x.1 ^ 2) + r.km1 * x.2 + (r.km1 + r.k2 + r.k1 * r.eT) * x.1 * x.2 +
      r.k0 * x.2 ^ 2 - r.k1 * r.eT * x.1 ^ 2 * x.2,
   -x.2 * (r.k1 * r.eT * x.1 * x.2 - r.k1 * x.1 - (r.km1 + r.k2) * x.2))
theorem printedPoincareU2Field_def (r : ReactionRates) (x : ℝ × ℝ) : r.printedPoincareU2Field x =
    (-r.k1 * (x.1 + x.1 ^ 2) + r.km1 * x.2 + (r.km1 + r.k2 + r.k1 * r.eT) * x.1 * x.2 +
        r.k0 * x.2 ^ 2 - r.k1 * r.eT * x.1 ^ 2 * x.2,
     -x.2 * (r.k1 * r.eT * x.1 * x.2 - r.k1 * x.1 - (r.km1 + r.k2) * x.2)) := by rfl
@[simp, grind =] theorem printedPoincareU2Field_fst (r : ReactionRates) (x : ℝ × ℝ) :
    (r.printedPoincareU2Field x).1 = -r.k1 * (x.1 + x.1 ^ 2) + r.km1 * x.2 +
      (r.km1 + r.k2 + r.k1 * r.eT) * x.1 * x.2 + r.k0 * x.2 ^ 2 -
      r.k1 * r.eT * x.1 ^ 2 * x.2 := by rfl
@[simp, grind =] theorem printedPoincareU2Field_snd (r : ReactionRates) (x : ℝ × ℝ) :
    (r.printedPoincareU2Field x).2 =
      -x.2 * (r.k1 * r.eT * x.1 * x.2 - r.k1 * x.1 - (r.km1 + r.k2) * x.2) := by rfl

/-- **Source Erratum (`openMM1.tex`, Appendix B, eq. `\eqref{mmopt2}`, line 1004)**: the printed
right-hand side `printedPoincareU2Field` disagrees with `poincareU2Field` by
$(2 k_1 (x_1 + x_1^2 - e_T x_1 x_3), 0)$, differing whenever $k_1 \neq 0$. -/
theorem mmopt2_printed_ne_actual (r : ReactionRates) :
    (∀ x : ℝ × ℝ, r.poincareU2Field x - r.printedPoincareU2Field x =
      (2 * r.k1 * (x.1 + x.1 ^ 2 - r.eT * x.1 * x.2), 0)) ∧
    (r.k1 ≠ 0 → r.printedPoincareU2Field (1, 0) ≠ r.poincareU2Field (1, 0)) ∧
    (exSubcritical.printedPoincareU2Field (1, 0) = (-2, 0) ∧
      exSubcritical.poincareU2Field (1, 0) = (2, 0)) := by
  refine ⟨fun x ↦ Prod.ext (by simp; ring) (by simp), fun hk1 h ↦ ?_,
    ⟨Prod.ext (by simp; norm_num) (by simp), Prod.ext (by simp; norm_num) (by simp)⟩⟩
  have h1 := congrArg Prod.fst h
  simp only [printedPoincareU2Field_fst, poincareU2Field_fst, mul_zero, add_zero, sub_zero,
    one_pow] at h1
  exact hk1 (by linarith)

theorem contDiff_poincareU1Field (r : ReactionRates) : ContDiff ℝ ⊤ r.poincareU1Field := by
  have h := funext r.poincareU1Field_def; rw [h]; fun_prop

theorem contDiff_poincareU2Field (r : ReactionRates) : ContDiff ℝ ⊤ r.poincareU2Field := by
  have h := funext r.poincareU2Field_def; rw [h]; fun_prop

theorem locallyLipschitzOn_poincareU1Field (r : ReactionRates) :
    LocallyLipschitzOn univ r.poincareU1Field := fun _ _ ↦
  let ⟨K, U, hU, hLip⟩ :=
    (r.contDiff_poincareU1Field.of_le (by simp)).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hLip⟩

theorem locallyLipschitzOn_poincareU2Field (r : ReactionRates) :
    LocallyLipschitzOn univ r.poincareU2Field := fun _ _ ↦
  let ⟨K, U, hU, hLip⟩ :=
    (r.contDiff_poincareU2Field.of_le (by simp)).contDiffAt.exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hLip⟩

private lemma hasDerivWithinAt_div_sqrt {u₁ u₂ a : ℝ → ℝ} {v₁ v₂ a' t : ℝ} {J : Set ℝ}
    (hu1 : HasDerivWithinAt u₁ v₁ J t) (hu2 : HasDerivWithinAt u₂ v₂ J t)
    (ha : HasDerivWithinAt a a' J t) :
    let q := 1 + u₁ t ^ 2 + u₂ t ^ 2; let d := Real.sqrt q
    HasDerivWithinAt (fun s ↦ a s / Real.sqrt (1 + u₁ s ^ 2 + u₂ s ^ 2))
      ((a' * q - a t * (u₁ t * v₁ + u₂ t * v₂)) / (d * q)) J t := by
  intro q d
  have hq : 0 < q := one_add_sq_pos (u₁ t) (u₂ t)
  have hd : 0 < d := Real.sqrt_pos.mpr hq
  have hrad : HasDerivWithinAt (fun s ↦ 1 + u₁ s ^ 2 + u₂ s ^ 2)
      (2 * (u₁ t * v₁ + u₂ t * v₂)) J t := by
    convert ((hasDerivWithinAt_const t J 1).add (hu1.pow 2)).add (hu2.pow 2) using 1; ring
  have hsq : HasDerivWithinAt (fun s ↦ Real.sqrt (1 + u₁ s ^ 2 + u₂ s ^ 2))
      ((u₁ t * v₁ + u₂ t * v₂) / d) J t := by
    refine ((Real.hasDerivAt_sqrt hq.ne').comp_hasDerivWithinAt t hrad).congr_deriv ?_
    field_simp [hd.ne']; ring
  refine (ha.div hsq hd.ne').congr_deriv ?_
  rw [← Real.sq_sqrt hq.le]; field_simp [hd.ne', hq.ne']; ring

private lemma hasDerivWithinAt_e3_div_sqrt {u₁ u₂ a b c : ℝ → ℝ} {v₁ v₂ a' b' c' t : ℝ}
    {J : Set ℝ} (hu1 : HasDerivWithinAt u₁ v₁ J t) (hu2 : HasDerivWithinAt u₂ v₂ J t)
    (ha : HasDerivWithinAt a a' J t) (hb : HasDerivWithinAt b b' J t)
    (hc : HasDerivWithinAt c c' J t) {Y : EuclideanSpace ℝ (Fin 3)}
    (h0 : let q := 1 + u₁ t ^ 2 + u₂ t ^ 2; let d := Real.sqrt q
      (a' * q - a t * (u₁ t * v₁ + u₂ t * v₂)) / (d * q) = Y 0)
    (h1 : let q := 1 + u₁ t ^ 2 + u₂ t ^ 2; let d := Real.sqrt q
      (b' * q - b t * (u₁ t * v₁ + u₂ t * v₂)) / (d * q) = Y 1)
    (h2 : let q := 1 + u₁ t ^ 2 + u₂ t ^ 2; let d := Real.sqrt q
      (c' * q - c t * (u₁ t * v₁ + u₂ t * v₂)) / (d * q) = Y 2) :
    HasDerivWithinAt (fun s ↦ let d := Real.sqrt (1 + u₁ s ^ 2 + u₂ s ^ 2)
      WithLp.toLp 2 ![a s / d, b s / d, c s / d]) Y J t :=
  ((e3CLE.hasFDerivAt.comp_hasDerivWithinAt t ((hasDerivWithinAt_div_sqrt hu1 hu2 ha).prodMk
    ((hasDerivWithinAt_div_sqrt hu1 hu2 hb).prodMk
      (hasDerivWithinAt_div_sqrt hu1 hu2 hc)))).congr_of_eventuallyEq
    (.of_forall fun _ ↦ fin3_ext rfl rfl rfl) (fin3_ext rfl rfl rfl)).congr_deriv
    (fin3_ext h0 h1 h2)

private lemma hasDerivWithinAt_e3_div_pair {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : HasDerivWithinAt γ v J t)
    {i j k : Fin 3} (hk : γ t k ≠ 0) {d : ℝ × ℝ}
    (h1 : (v i * γ t k - γ t i * v k) / γ t k ^ 2 = d.1)
    (h2 : (v j * γ t k - γ t j * v k) / γ t k ^ 2 = d.2) :
    HasDerivWithinAt (fun s ↦ (γ s i / γ s k, γ s j / γ s k)) d J t := by
  have hc (m : Fin 3) : HasDerivWithinAt (fun s ↦ γ s m) (v m) J t :=
    (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
      t hγ
  exact (((hc i).div (hc k) hk).prodMk ((hc j).div (hc k) hk)).congr_deriv (Prod.ext h1 h2)

/-- Smooth orbital conjugacy between `sphereField` on `poincareSphere ∩ {X | X 2 ≠ 0}` and
`ReactionRates.field` under `centralProj`. -/
theorem hasDerivWithinAt_centralProj_of_sphereField (r : ReactionRates)
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ t ∈ J, γ t ∈ poincareSphere) (hpos : ∀ t ∈ J, γ t 2 ≠ 0)
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (r.sphereField (γ t)) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ centralProj (γ s))
      ((γ t 2) • r.field (centralProj (γ t))) J t :=
  hasDerivWithinAt_e3_div_pair (hγ t ht) (hpos t ht)
    (by simp only [Prod.smul_fst, smul_eq_mul, centralProj_fst, centralProj_snd, field_apply,
          sDot_apply, sphereField_apply_zero, sphereField_apply_two,
          r.homogSDot_div_sq (hpos t ht), r.homogCDot_div_sq (hpos t ht)]
        rw [mem_poincareSphere_iff.mp (hS t ht)]; field_simp [hpos t ht]; ring)
    (by simp only [Prod.smul_snd, smul_eq_mul, centralProj_fst, centralProj_snd, field_apply,
          cDot_apply, sphereField_apply_one, sphereField_apply_two,
          r.homogSDot_div_sq (hpos t ht), r.homogCDot_div_sq (hpos t ht)]
        rw [mem_poincareSphere_iff.mp (hS t ht)]; field_simp [hpos t ht]; ring)

/-- Smooth orbital conjugacy from `ReactionRates.field` to `sphereField` via
`liftUpperHemisphere`. -/
theorem hasDerivWithinAt_liftUpperHemisphere_of_field (r : ReactionRates)
    {J : Set ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ∀ t ∈ J, HasDerivWithinAt x (r.field (x t)) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ liftUpperHemisphere (x s))
      (Real.sqrt (1 + (x t).1 ^ 2 + (x t).2 ^ 2) •
        r.sphereField (liftUpperHemisphere (x t))) J t := by
  have hx1 := (hx t ht).fst; have hx2 := (hx t ht).snd
  have h2 := Real.sq_sqrt (one_add_sq_pos (x t).1 (x t).2).le
  refine hasDerivWithinAt_e3_div_sqrt hx1 hx2 hx1 hx2 (hasDerivWithinAt_const t J 1) ?_ ?_ ?_ <;>
    simp only [PiLp.smul_apply, smul_eq_mul, sphereField_apply_zero, sphereField_apply_one,
      sphereField_apply_two, homogSDot_apply, homogCDot_apply, liftUpperHemisphere_zero,
      liftUpperHemisphere_one, liftUpperHemisphere_two, field_apply, sDot_apply, cDot_apply] <;>
    · field_simp [(one_add_sq_pos _ _).ne', (sqrt_den_pos _ _).ne']; simp only [h2]; ring

/-- Smooth orbital conjugacy between `sphereField` on `poincareSphere ∩ {X | X 0 ≠ 0}` and
`poincareU1Field` under `projChartU1`. -/
theorem hasDerivWithinAt_projChartU1_of_sphereField (r : ReactionRates)
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ t ∈ J, γ t ∈ poincareSphere) (hpos : ∀ t ∈ J, γ t 0 ≠ 0)
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (r.sphereField (γ t)) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ projChartU1 (γ s))
      ((γ t 0) • r.poincareU1Field (projChartU1 (γ t))) J t :=
  hasDerivWithinAt_e3_div_pair (hγ t ht) (hpos t ht)
    (by simp only [Prod.smul_fst, smul_eq_mul, projChartU1_fst, projChartU1_snd,
          poincareU1Field_fst, sphereField_apply_zero, sphereField_apply_one, homogSDot_apply,
          homogCDot_apply]
        rw [mem_poincareSphere_iff.mp (hS t ht)]; field_simp [hpos t ht]; ring)
    (by simp only [Prod.smul_snd, smul_eq_mul, projChartU1_fst, projChartU1_snd,
          poincareU1Field_snd, sphereField_apply_zero, sphereField_apply_two, homogSDot_apply,
          homogCDot_apply]
        rw [mem_poincareSphere_iff.mp (hS t ht)]; field_simp [hpos t ht]; ring)

/-- Smooth orbital conjugacy from `poincareU1Field` to `sphereField` via `liftChartU1`. -/
theorem hasDerivWithinAt_liftChartU1_of_poincareU1 (r : ReactionRates)
    {J : Set ℝ} {u : ℝ → ℝ × ℝ}
    (hu : ∀ t ∈ J, HasDerivWithinAt u (r.poincareU1Field (u t)) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ liftChartU1 (u s))
      (Real.sqrt (1 + (u t).1 ^ 2 + (u t).2 ^ 2) •
        r.sphereField (liftChartU1 (u t))) J t := by
  have hu1 := (hu t ht).fst; have hu2 := (hu t ht).snd
  have h2 := Real.sq_sqrt (one_add_sq_pos (u t).1 (u t).2).le
  refine hasDerivWithinAt_e3_div_sqrt hu1 hu2 (hasDerivWithinAt_const t J 1) hu1 hu2 ?_ ?_ ?_ <;>
    simp only [PiLp.smul_apply, smul_eq_mul, sphereField_apply_zero, sphereField_apply_one,
      sphereField_apply_two, homogSDot_apply, homogCDot_apply, liftChartU1_zero,
      liftChartU1_one, liftChartU1_two, poincareU1Field_fst, poincareU1Field_snd] <;>
    · field_simp [(one_add_sq_pos _ _).ne', (sqrt_den_pos _ _).ne']; simp only [h2]; ring

/-- Smooth orbital conjugacy between `sphereField` on `poincareSphere ∩ {X | X 1 ≠ 0}` and
`poincareU2Field` under `projChartU2`. -/
theorem hasDerivWithinAt_projChartU2_of_sphereField (r : ReactionRates)
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ t ∈ J, γ t ∈ poincareSphere) (hpos : ∀ t ∈ J, γ t 1 ≠ 0)
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (r.sphereField (γ t)) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ projChartU2 (γ s))
      ((γ t 1) • r.poincareU2Field (projChartU2 (γ t))) J t :=
  hasDerivWithinAt_e3_div_pair (hγ t ht) (hpos t ht)
    (by simp only [Prod.smul_fst, smul_eq_mul, projChartU2_fst, projChartU2_snd,
          poincareU2Field_fst, sphereField_apply_zero, sphereField_apply_one, homogSDot_apply,
          homogCDot_apply]
        rw [mem_poincareSphere_iff.mp (hS t ht)]; field_simp [hpos t ht]; ring)
    (by simp only [Prod.smul_snd, smul_eq_mul, projChartU2_fst, projChartU2_snd,
          poincareU2Field_snd, sphereField_apply_one, sphereField_apply_two, homogSDot_apply,
          homogCDot_apply]
        rw [mem_poincareSphere_iff.mp (hS t ht)]; field_simp [hpos t ht]; ring)

/-- Smooth orbital conjugacy from `poincareU2Field` to `sphereField` via `liftChartU2`. -/
theorem hasDerivWithinAt_liftChartU2_of_poincareU2 (r : ReactionRates)
    {J : Set ℝ} {u : ℝ → ℝ × ℝ}
    (hu : ∀ t ∈ J, HasDerivWithinAt u (r.poincareU2Field (u t)) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ liftChartU2 (u s))
      (Real.sqrt (1 + (u t).1 ^ 2 + (u t).2 ^ 2) •
        r.sphereField (liftChartU2 (u t))) J t := by
  have hu1 := (hu t ht).fst; have hu2 := (hu t ht).snd
  have h2 := Real.sq_sqrt (one_add_sq_pos (u t).1 (u t).2).le
  refine hasDerivWithinAt_e3_div_sqrt hu1 hu2 hu1 (hasDerivWithinAt_const t J 1) hu2 ?_ ?_ ?_ <;>
    simp only [PiLp.smul_apply, smul_eq_mul, sphereField_apply_zero, sphereField_apply_one,
      sphereField_apply_two, homogSDot_apply, homogCDot_apply, liftChartU2_zero,
      liftChartU2_one, liftChartU2_two, poincareU2Field_fst, poincareU2Field_snd] <;>
    · field_simp [(one_add_sq_pos _ _).ne', (sqrt_den_pos _ _).ne']; simp only [h2]; ring

end ReactionRates

end Papers.arxiv_2101_05532
