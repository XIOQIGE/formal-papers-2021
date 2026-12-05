module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062, https://arxiv.org/abs/2107.13062, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytical Plate, Beam, and Displacement-Norm Benchmarks for Peridynamic Kirchhoff–Love Shells

Analytical plate, pure-bending beam, and displacement-norm benchmarks from Section 4 of
Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, and Yuri Bazilevs (`arXiv:2107.13062v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13062.flexuralRigidity`, `Papers.arxiv_2107_13062.planarPartial`,
  `Papers.arxiv_2107_13062.planarLaplacian`, `Papers.arxiv_2107_13062.planarBiharmonic`,
  `Papers.arxiv_2107_13062.IsClampedCircularPlateSol`,
  `Papers.arxiv_2107_13062.paperCircularPlateDeflection`,
  `Papers.arxiv_2107_13062.clampedCircularPlateDeflection`,
  `Papers.arxiv_2107_13062.paperCircularPlateDeflection_discrepancy`,
  `Papers.arxiv_2107_13062.isClampedCircularPlateSol_clampedCircularPlateDeflection`.
- `Papers.arxiv_2107_13062.rectSet`, `Papers.arxiv_2107_13062.IsSimplySupportedPlateSol`,
  `Papers.arxiv_2107_13062.dirichlet_harmonic_energy_eq_zero`,
  `Papers.arxiv_2107_13062.eq_zero_on_rectSet_of_harmonic_dirichlet`,
  `Papers.arxiv_2107_13062.eq_on_rectSet_of_isSimplySupportedPlateSol`,
  `Papers.arxiv_2107_13062.paperSinCosLoad`,
  `Papers.arxiv_2107_13062.navierMaxDeflection`,
  `Papers.arxiv_2107_13062.paperSinCosLoad_center_discrepancy`,
  `Papers.arxiv_2107_13062.navierCenteredSol`, `Papers.arxiv_2107_13062.navierShiftedSol`,
  `Papers.arxiv_2107_13062.eq_navierCenteredSol_of_isSimplySupportedPlateSol`,
  `Papers.arxiv_2107_13062.eq_navierShiftedSol_of_isSimplySupportedPlateSol`.
- `Papers.arxiv_2107_13062.beamSecondMoment`, `Papers.arxiv_2107_13062.eulerBernoulliMoment`,
  `Papers.arxiv_2107_13062.pureBendingArc`, `Papers.arxiv_2107_13062.norm_deriv_pureBendingArc`,
  `Papers.arxiv_2107_13062.norm_deriv_deriv_pureBendingArc`,
  `Papers.arxiv_2107_13062.followerForceMag`,
  `Papers.arxiv_2107_13062.followerForceVec`, `Papers.arxiv_2107_13062.followerRowBodyForce`,
  `Papers.arxiv_2107_13062.norm_followerForceVec_couple_moment`,
  `Papers.arxiv_2107_13062.dispVectorNorm`,
  `Papers.arxiv_2107_13062.dispVectorNorm_eq_zero_iff`,
  `Papers.arxiv_2107_13062.dispVectorNorm_add_le`.

## Source correspondence

- `main.tex` (`arXiv:2107.13062v1`):
  `\label{sec:clamped_circular_plate}` (1201–1227), `\label{sec:plate_under_sinusoidal_pressure}`
  (1229–1248), `\label{sec:cantilever_beam}` (1345–1381), `\label{eqn:Unorm}` (1400–1407).

## Formalization Notes

1. `\label{sec:clamped_circular_plate}` (1207): `-(q / (64 D)) (x² + y² - R²)` omits the outer
   square (`paperCircularPlateDeflection_discrepancy`); `clampedCircularPlateDeflection` repairs it.
2. `\label{sec:plate_under_sinusoidal_pressure}` (1232–1236): on `(0, L) × (0, L)` under
   `p₀ sin(π X / L) cos(π Y / L)`, `Y ↦ L - Y` antisymmetry forces `w(L / 2, L / 2) = 0`
   (`paperSinCosLoad_center_discrepancy`); `navierCenteredSol` and `navierShiftedSol` repair it. -/

public section
namespace Papers.arxiv_2107_13062
open MeasureTheory Set
open scoped BigOperators ContDiff Interval

private noncomputable def swap2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, x 0]
private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
private lemma toLp_fin3_norm_sq (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
private lemma contDiff_coord_fin2 {n : WithTop ℕ∞} (i : Fin 2) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
private lemma contDiff_toLp_fin2 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {n : WithTop ℕ∞} {f g : α → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun a ↦ (WithLp.toLp 2 ![f a, g a] : EuclideanSpace ℝ (Fin 2))) := by
  change ContDiff ℝ n
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘ fun a i ↦ ![f a, g a] i)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr ?_); intro i; fin_cases i <;> assumption
private lemma continuous_pair_toLp_fin2 :
    Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) :=
  (contDiff_toLp_fin2 (n := 0) contDiff_fst contDiff_snd).continuous
private lemma hasDerivAt_toLp_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s) (h₂ : HasDerivAt f₂ d₂ s) :
    HasDerivAt (fun t ↦ (WithLp.toLp 2 ![f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 ![d₀, d₁, d₂]) s := by
  have h3 : ∀ a b c : ℝ, (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
        c • EuclideanSpace.single 2 1 := fun a b c ↦ by ext i; fin_cases i <;> simp
  simp_rw [h3]; exact ((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)

/-! ### Section 1: Flexural Rigidity and Genuine Planar Biharmonic Operator -/

/-- Isotropic Kirchhoff–Love plate flexural rigidity `D = E h³ / (12 (1 - ν²))`. -/
noncomputable def flexuralRigidity (E h nu : ℝ) : ℝ := E * h ^ 3 / (12 * (1 - nu ^ 2))
theorem flexuralRigidity_def (E h nu : ℝ) :
    flexuralRigidity E h nu = E * h ^ 3 / (12 * (1 - nu ^ 2)) := by rfl
/-- Positivity of `flexuralRigidity E h nu` for `0 < E`, `0 < h`, and `|nu| < 1`. -/
theorem flexuralRigidity_pos {E h nu : ℝ} (hE : 0 < E) (hh : 0 < h) (hnu : |nu| < 1) :
    0 < flexuralRigidity E h nu :=
  div_pos (mul_pos hE (pow_pos hh 3)) (by nlinarith [abs_lt.mp hnu])
/-- Coordinate partial derivative `∂ᵢ w(x)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPartial (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  deriv (fun t : ℝ ↦ w (x + t • EuclideanSpace.single i 1)) 0
theorem planarPartial_def (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial i w x = deriv (fun t : ℝ ↦ w (x + t • EuclideanSpace.single i 1)) 0 := by rfl
/-- Two-dimensional Laplacian `Δw = ∂₀²w + ∂₁²w` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarLaplacian (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun x ↦ planarPartial 0 (planarPartial 0 w) x + planarPartial 1 (planarPartial 1 w) x
@[simp, grind =] theorem planarLaplacian_apply (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : planarLaplacian w x =
      planarPartial 0 (planarPartial 0 w) x + planarPartial 1 (planarPartial 1 w) x := by rfl
/-- Two-dimensional biharmonic operator `Δ²w = Δ(Δw)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarBiharmonic (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ := planarLaplacian (planarLaplacian w)
theorem planarBiharmonic_def (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarBiharmonic w = planarLaplacian (planarLaplacian w) := by rfl
private lemma planarPartial_one_swap (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial 1 w x = planarPartial 0 (fun y ↦ w (swap2 y)) (swap2 x) := by
  rw [planarPartial_def, planarPartial_def]
  congr 1; ext t; congr 1; ext i; fin_cases i <;> simp [swap2]
private lemma planarPartial_zero_eq (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial 0 w x = deriv (fun s : ℝ ↦ w (WithLp.toLp 2 ![s, x 1])) (x 0) := by
  have hf : (fun t : ℝ ↦ w (x + t • EuclideanSpace.single 0 1)) =
      fun t ↦ w (WithLp.toLp 2 ![x 0 + t, x 1]) :=
    funext fun t ↦ congrArg w (by ext i; fin_cases i <;> simp)
  rw [planarPartial_def, hf,
    deriv_comp_const_add (fun s : ℝ ↦ w (WithLp.toLp 2 ![s, x 1])) (x 0) 0, add_zero]
private lemma planarPartial_one_eq (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial 1 w x = deriv (fun s : ℝ ↦ w (WithLp.toLp 2 ![x 0, s])) (x 1) := by
  rw [planarPartial_one_swap, planarPartial_zero_eq]; rfl
/-- Connection between `planarPartial i w x` and `fderiv ℝ w x (EuclideanSpace.single i 1)`. -/
theorem planarPartial_eq_fderiv_single {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hw : DifferentiableAt ℝ w x) (i : Fin 2) :
    planarPartial i w x = fderiv ℝ w x (EuclideanSpace.single i 1) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add x
  exact ((show HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • EuclideanSpace.single i 1) by
    simpa using hw.hasFDerivAt).comp_hasDerivAt 0 hline).deriv
/-- For `w` differentiable at `x`, `fderiv ℝ w x = 0` iff both `planarPartial`s vanish at `x`. -/
theorem fderiv_eq_zero_iff_planarPartial_eq_zero {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ w x = 0 ↔ planarPartial 0 w x = 0 ∧ planarPartial 1 w x = 0 := by
  rw [planarPartial_eq_fderiv_single hw 0, planarPartial_eq_fderiv_single hw 1]
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ ?_⟩
  ext v; rw [show v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 by
    ext i; fin_cases i <;> simp, map_add, map_smul, map_smul, h0, h1]; simp
@[simp] theorem planarPartial_const (i : Fin 2) (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial i (fun _ ↦ c) x = 0 := by simp [planarPartial]
@[simp] theorem planarLaplacian_const (c : ℝ) :
    planarLaplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = 0 := by
  have h (i : Fin 2) : planarPartial i (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) = fun _ ↦ 0 := by
    ext y; simp
  ext x; simp [planarLaplacian, h]
@[simp, grind =] theorem planarPartial_neg (i : Fin 2) (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarPartial i (-w) = -planarPartial i w := by ext x; simp [planarPartial]
@[simp, grind =] theorem planarPartial_const_smul (i : Fin 2) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) : planarPartial i (c • w) = c • planarPartial i w := by
  ext x; simp [planarPartial, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]
@[simp, grind =] theorem planarLaplacian_neg (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarLaplacian (-w) = -planarLaplacian w := by ext x; simp [planarLaplacian, add_comm]
@[simp, grind =] theorem planarLaplacian_const_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarLaplacian (c • w) = c • planarLaplacian w := by ext x; simp [planarLaplacian, mul_add]
@[simp, grind =] theorem planarBiharmonic_neg (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarBiharmonic (-w) = -planarBiharmonic w := by simp [planarBiharmonic]
@[simp, grind =] theorem planarBiharmonic_const_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    planarBiharmonic (c • w) = c • planarBiharmonic w := by simp [planarBiharmonic]
private lemma contDiff_planarPartial {n : ℕ} {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiff ℝ (n + 1) w) (i : Fin 2) : ContDiff ℝ n (planarPartial i w) := by
  have heq : planarPartial i w =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘ fderiv ℝ w :=
    funext fun x ↦ planarPartial_eq_fderiv_single (hw.differentiable (by simp) x) i
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp
    (hw.fderiv_right (m := n) (by norm_cast))
private lemma contDiff_planarLaplacian {n : ℕ} {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiff ℝ (n + 2) w) : ContDiff ℝ n (planarLaplacian w) :=
  (contDiff_planarPartial (contDiff_planarPartial (n := n + 1) hw 0) 0).add
    (contDiff_planarPartial (contDiff_planarPartial (n := n + 1) hw 1) 1)
/-- Additivity of `planarPartial` at a point where both functions are differentiable. -/
theorem planarPartial_add {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : DifferentiableAt ℝ w₁ x) (hw₂ : DifferentiableAt ℝ w₂ x) (i : Fin 2) :
    planarPartial i (w₁ + w₂) x = planarPartial i w₁ x + planarPartial i w₂ x := by
  rw [planarPartial_eq_fderiv_single (hw₁.add hw₂) i, planarPartial_eq_fderiv_single hw₁ i,
    planarPartial_eq_fderiv_single hw₂ i, fderiv_add hw₁ hw₂, add_apply]
/-- Additivity of `planarLaplacian` on `C^2` functions. -/
theorem planarLaplacian_add {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂) :
    planarLaplacian (w₁ + w₂) = planarLaplacian w₁ + planarLaplacian w₂ := by
  let hp (u) (hu : ContDiff ℝ 2 u) i := (contDiff_planarPartial (n := 1) hu i).differentiable
    one_ne_zero
  have hsum : ∀ i, planarPartial i (w₁ + w₂) = planarPartial i w₁ + planarPartial i w₂ := fun i ↦
    funext fun y ↦ planarPartial_add (hw₁.differentiable (by simp) y)
      (hw₂.differentiable (by simp) y) i
  ext x; simp only [planarLaplacian_apply, Pi.add_apply, hsum]
  rw [planarPartial_add (hp w₁ hw₁ 0 x) (hp w₂ hw₂ 0 x) 0,
    planarPartial_add (hp w₁ hw₁ 1 x) (hp w₂ hw₂ 1 x) 1]; ring
/-- Subtraction law for `planarLaplacian` on `C^2` functions. -/
theorem planarLaplacian_sub {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw₁ : ContDiff ℝ 2 w₁) (hw₂ : ContDiff ℝ 2 w₂) :
    planarLaplacian (w₁ - w₂) = planarLaplacian w₁ - planarLaplacian w₂ := by
  rw [sub_eq_add_neg, planarLaplacian_add (w₂ := -w₂) hw₁ hw₂.neg, planarLaplacian_neg,
    sub_eq_add_neg]
/-- Additivity of `planarBiharmonic` on `C^4` functions. -/
theorem planarBiharmonic_add {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw₁ : ContDiff ℝ 4 w₁) (hw₂ : ContDiff ℝ 4 w₂) :
    planarBiharmonic (w₁ + w₂) = planarBiharmonic w₁ + planarBiharmonic w₂ := by
  rw [planarBiharmonic_def, planarBiharmonic_def, planarBiharmonic_def,
    planarLaplacian_add (hw₁.of_le (by norm_num)) (hw₂.of_le (by norm_num)),
    planarLaplacian_add (contDiff_planarLaplacian (n := 2) hw₁)
      (contDiff_planarLaplacian (n := 2) hw₂)]
/-- Subtraction law for `planarBiharmonic` on `C^4` functions. -/
theorem planarBiharmonic_sub {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw₁ : ContDiff ℝ 4 w₁) (hw₂ : ContDiff ℝ 4 w₂) :
    planarBiharmonic (w₁ - w₂) = planarBiharmonic w₁ - planarBiharmonic w₂ := by
  rw [sub_eq_add_neg, planarBiharmonic_add (w₂ := -w₂) hw₁ hw₂.neg, planarBiharmonic_neg,
    sub_eq_add_neg]
private lemma planarLaplacian_separable (c : ℝ) (f g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarLaplacian (fun y ↦ c * f (y 0) * g (y 1)) x =
      c * deriv (deriv f) (x 0) * g (x 1) + c * f (x 0) * deriv (deriv g) (x 1) := by
  have hp0 : ∀ c' (u v : ℝ → ℝ), planarPartial 0 (fun y ↦ c' * u (y 0) * v (y 1)) =
      fun y ↦ c' * deriv u (y 0) * v (y 1) := fun c' u v ↦ funext fun y ↦ by
    rw [planarPartial_zero_eq]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (fun s : ℝ ↦ c' * u s * v (y 1)) = fun s ↦ (c' * v (y 1)) * u s by ext s; ring,
      deriv_const_mul_field]; ring
  have hp1 : ∀ h : ℝ → ℝ, planarPartial 1 (fun y ↦ c * f (y 0) * h (y 1)) =
      fun y ↦ c * f (y 0) * deriv h (y 1) := fun h ↦ funext fun y ↦ by
    have hs : (fun z : EuclideanSpace ℝ (Fin 2) ↦ c * f ((swap2 z) 0) * h ((swap2 z) 1)) =
        fun z ↦ c * h (z 0) * f (z 1) := by ext z; simp [swap2]; ring
    rw [planarPartial_one_swap, hs, hp0 c h f]; simp [swap2]; ring
  rw [planarLaplacian_apply, hp0 c f g, hp0 c (deriv f) g, hp1 g, hp1 (deriv g)]

/-! ### Section 2: Clamped Circular Plate — Statement Discrepancy and Repaired Solution -/

/-- Classical `C⁴` solution predicate for a clamped circular Kirchhoff–Love plate. -/
def IsClampedCircularPlateSol (R D q : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ 4 w ∧ (∀ x, ‖x‖ < R → D * planarBiharmonic w x = -q) ∧
    (∀ x, ‖x‖ = R → w x = 0 ∧ fderiv ℝ w x = 0)
@[simp, grind =] theorem isClampedCircularPlateSol_iff (R D q : ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) : IsClampedCircularPlateSol R D q w ↔
      ContDiff ℝ 4 w ∧ (∀ x, ‖x‖ < R → D * planarBiharmonic w x = -q) ∧
        (∀ x, ‖x‖ = R → w x = 0 ∧ fderiv ℝ w x = 0) := Iff.rfl
/-- The quadratic expression `-(q / (64 D)) (x₀² + x₁² - R²)` omitting the outer exponent `2`. -/
noncomputable def paperCircularPlateDeflection (R D q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(q / (64 * D)) * (x 0 ^ 2 + x 1 ^ 2 - R ^ 2)
theorem paperCircularPlateDeflection_def (R D q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperCircularPlateDeflection R D q x = -(q / (64 * D)) * (x 0 ^ 2 + x 1 ^ 2 - R ^ 2) := by rfl
/-- The classical quartic Kirchhoff–Love deflection `-(q / (64 D)) (x₀² + x₁² - R²)²`. -/
noncomputable def clampedCircularPlateDeflection (R D q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(q / (64 * D)) * (x 0 ^ 2 + x 1 ^ 2 - R ^ 2) ^ 2
theorem clampedCircularPlateDeflection_def (R D q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    clampedCircularPlateDeflection R D q x =
      -(q / (64 * D)) * (x 0 ^ 2 + x 1 ^ 2 - R ^ 2) ^ 2 := by rfl
private lemma contDiff_paperPlate {n : WithTop ℕ∞} (R D q : ℝ) :
    ContDiff ℝ n (paperCircularPlateDeflection R D q) :=
  contDiff_const.mul (((contDiff_coord_fin2 0).pow 2).add ((contDiff_coord_fin2 1).pow 2) |>.sub
    contDiff_const)
private lemma contDiff_clampedPlate {n : WithTop ℕ∞} (R D q : ℝ) :
    ContDiff ℝ n (clampedCircularPlateDeflection R D q) :=
  contDiff_const.mul ((((contDiff_coord_fin2 0).pow 2).add ((contDiff_coord_fin2 1).pow 2) |>.sub
    contDiff_const).pow 2)
private lemma planarLaplacian_rad_quad (a b : ℝ) :
    planarLaplacian (fun x ↦ a * (x 0 ^ 2 + x 1 ^ 2 - b)) = fun _ ↦ 4 * a := by
  have hp0 : planarPartial 0 (fun x ↦ a * (x 0 ^ 2 + x 1 ^ 2 - b)) = fun y ↦ 2 * a * y 0 := by
    ext y; rw [planarPartial_zero_eq]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (((((hasDerivAt_pow 2 (y 0)).add_const (y 1 ^ 2)).sub_const b).const_mul a
      ).congr_deriv (by ring)).deriv
  have hp1 : planarPartial 1 (fun x ↦ a * (x 0 ^ 2 + x 1 ^ 2 - b)) = fun y ↦ 2 * a * y 1 := by
    ext y; rw [planarPartial_one_swap]
    have hs : (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * ((swap2 z) 0 ^ 2 + (swap2 z) 1 ^ 2 - b)) =
        fun z ↦ a * (z 0 ^ 2 + z 1 ^ 2 - b) := by ext z; simp [swap2, add_comm]
    rw [hs, hp0]; simp [swap2]
  have hd2 : ∀ t : ℝ, deriv (fun s : ℝ ↦ 2 * a * s) t = 2 * a := fun t ↦
    (((hasDerivAt_id t).const_mul (2 * a)).congr_deriv (by ring)).deriv
  ext x; rw [planarLaplacian_apply, hp0, hp1, planarPartial_zero_eq, planarPartial_one_eq]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hd2, hd2]; ring
@[simp, grind =] theorem planarPartial_zero_paperCircularPlateDeflection (R D q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial 0 (paperCircularPlateDeflection R D q) x = -(q * x 0) / (32 * D) := by
  rw [planarPartial_zero_eq]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (((((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).sub_const (R ^ 2)).const_mul
    (-(q / (64 * D)))).congr_deriv (by ring)).deriv
@[simp, grind =] theorem planarLaplacian_paperCircularPlateDeflection (R D q : ℝ) :
    planarLaplacian (paperCircularPlateDeflection R D q) = fun _ ↦ -(q / (16 * D)) := by
  change planarLaplacian (fun x ↦ (-(q / (64 * D))) * (x 0 ^ 2 + x 1 ^ 2 - R ^ 2)) = _
  rw [planarLaplacian_rad_quad]; ext x; ring
/-- The quadratic formula `paperCircularPlateDeflection R D q` has identically zero biharmonic. -/
@[simp, grind =] theorem planarBiharmonic_paperCircularPlateDeflection (R D q : ℝ) :
    planarBiharmonic (paperCircularPlateDeflection R D q) = 0 := by
  rw [planarBiharmonic_def, planarLaplacian_paperCircularPlateDeflection, planarLaplacian_const]
/-- For all `0 < R`, `0 < D`, and `q ≠ 0`, `paperCircularPlateDeflection R D q` has vanishing
biharmonic, nonzero radial slope at `(R, 0)`, and fails `IsClampedCircularPlateSol R D q`. -/
theorem paperCircularPlateDeflection_discrepancy {R D q : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hq : q ≠ 0) :
    planarBiharmonic (paperCircularPlateDeflection R D q) = 0 ∧
      D * planarBiharmonic (paperCircularPlateDeflection R D q) 0 = 0 ∧
      D * planarBiharmonic (paperCircularPlateDeflection R D q) 0 ≠ -q ∧
      ‖(WithLp.toLp 2 ![R, 0] : EuclideanSpace ℝ (Fin 2))‖ = R ∧
      planarPartial 0 (paperCircularPlateDeflection R D q) (WithLp.toLp 2 ![R, 0]) =
        -(q * R) / (32 * D) ∧
      planarPartial 0 (paperCircularPlateDeflection R D q) (WithLp.toLp 2 ![R, 0]) ≠ 0 ∧
      fderiv ℝ (paperCircularPlateDeflection R D q) (WithLp.toLp 2 ![R, 0]) ≠ 0 ∧
      ¬ IsClampedCircularPlateSol R D q (paperCircularPlateDeflection R D q) := by
  let xR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
  let w := paperCircularPlateDeflection R D q
  have hbi : planarBiharmonic w = 0 := planarBiharmonic_paperCircularPlateDeflection R D q
  have hbi_ne : D * planarBiharmonic w 0 ≠ -q := by simp [hbi, Ne.symm (neg_ne_zero.mpr hq)]
  have hsq : ‖xR‖ ^ 2 = R ^ 2 := by rw [norm_sq_fin2]; simp [xR]
  have hp0 : planarPartial 0 w xR = -(q * R) / (32 * D) := by
    simp [w, xR, planarPartial_zero_paperCircularPlateDeflection]
  have hp0_ne : planarPartial 0 w xR ≠ 0 := by
    rw [hp0]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hq hR.ne')) (by positivity)
  exact ⟨hbi, by simp, hbi_ne, by nlinarith [norm_nonneg xR], hp0, hp0_ne,
    fun hf0 ↦ hp0_ne ((fderiv_eq_zero_iff_planarPartial_eq_zero
      ((contDiff_paperPlate (n := 1) R D q).differentiable one_ne_zero xR)).mp hf0).1,
    fun hsol ↦ hbi_ne (hsol.2.1 0 (by simpa using hR))⟩
/-- Circular-plate counterexample at `R = 10`, `h = 0.1`, `E = 10⁵`, `ν = 0.3`, `q = 10⁻³`. -/
theorem not_isClampedCircularPlateSol_paperCircularPlate_benchmark :
    ¬ IsClampedCircularPlateSol 10 (flexuralRigidity (10 ^ 5) (1 / 10) (3 / 10)) (10 ^ (-3 : ℤ))
      (paperCircularPlateDeflection 10 (flexuralRigidity (10 ^ 5) (1 / 10) (3 / 10))
        (10 ^ (-3 : ℤ))) := (paperCircularPlateDeflection_discrepancy (by norm_num)
  (flexuralRigidity_pos (by norm_num) (by norm_num) (by norm_num)) (by norm_num)).2.2.2.2.2.2.2
private lemma planarPartial_clampedPlate (R D q : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarPartial 0 (clampedCircularPlateDeflection R D q) x =
        -(q / (16 * D)) * (x 0 ^ 2 + x 1 ^ 2 - R ^ 2) * x 0 ∧
      planarPartial 1 (clampedCircularPlateDeflection R D q) x =
        -(q / (16 * D)) * (x 0 ^ 2 + x 1 ^ 2 - R ^ 2) * x 1 := by
  have hp0 : ∀ y : EuclideanSpace ℝ (Fin 2),
      planarPartial 0 (clampedCircularPlateDeflection R D q) y =
        -(q / (16 * D)) * (y 0 ^ 2 + y 1 ^ 2 - R ^ 2) * y 0 := fun y ↦ by
    rw [planarPartial_zero_eq]; dsimp only [clampedCircularPlateDeflection, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hi : HasDerivAt (fun s : ℝ ↦ s ^ 2 + y 1 ^ 2 - R ^ 2) (2 * y 0) (y 0) :=
      (((hasDerivAt_pow 2 (y 0)).add_const (y 1 ^ 2)).sub_const (R ^ 2)).congr_deriv (by ring)
    have hm : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + y 1 ^ 2 - R ^ 2) * (s ^ 2 + y 1 ^ 2 - R ^ 2))
        (4 * (y 0 ^ 2 + y 1 ^ 2 - R ^ 2) * y 0) (y 0) := (hi.mul hi).congr_deriv (by ring)
    have hp : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + y 1 ^ 2 - R ^ 2) ^ 2)
        (4 * (y 0 ^ 2 + y 1 ^ 2 - R ^ 2) * y 0) (y 0) := by simpa only [sq] using hm
    exact ((hp.const_mul (-(q / (64 * D)))).congr_deriv (by ring)).deriv
  refine ⟨hp0 x, ?_⟩; rw [planarPartial_one_swap, show (fun z ↦
    clampedCircularPlateDeflection R D q (swap2 z)) = clampedCircularPlateDeflection R D q by
      ext z; simp [clampedCircularPlateDeflection, swap2, add_comm], hp0]
  simp [swap2, add_comm]
/-- Constant biharmonic `-(q / D)` of `clampedCircularPlateDeflection R D q`. -/
@[simp, grind =] theorem planarBiharmonic_clampedCircularPlateDeflection (R D q : ℝ) :
    planarBiharmonic (clampedCircularPlateDeflection R D q) = fun _ ↦ -(q / D) := by
  have hcub : ∀ c b t : ℝ, deriv (fun s : ℝ ↦ c * (s ^ 3 + b * s)) t = c * (3 * t ^ 2 + b) := by
    intro c b t; have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3 + b * s) (3 * t ^ 2 + b) t :=
      ((hasDerivAt_pow 3 t).add ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)
    exact (hp.const_mul c).deriv
  have hlap : planarLaplacian (clampedCircularPlateDeflection R D q) =
      fun x ↦ (-(q / (4 * D))) * (x 0 ^ 2 + x 1 ^ 2 - R ^ 2 / 2) := by
    ext x
    rw [planarLaplacian_apply, show planarPartial 0 (clampedCircularPlateDeflection R D q) =
        fun y ↦ -(q / (16 * D)) * (y 0 ^ 3 + (y 1 ^ 2 - R ^ 2) * y 0) from funext fun y ↦ by
          rw [(planarPartial_clampedPlate R D q y).1]; ring,
      show planarPartial 1 (clampedCircularPlateDeflection R D q) =
        fun y ↦ -(q / (16 * D)) * (y 1 ^ 3 + (y 0 ^ 2 - R ^ 2) * y 1) from funext fun y ↦ by
          rw [(planarPartial_clampedPlate R D q y).2]; ring,
      planarPartial_zero_eq, planarPartial_one_eq]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hcub, hcub]; ring
  rw [planarBiharmonic_def, hlap, planarLaplacian_rad_quad]; ext x; ring
/-- For all `R`, `D ≠ 0`, and `q`, `clampedCircularPlateDeflection R D q` solves
`IsClampedCircularPlateSol R D q` (with `D Δ²w = -q` everywhere on `ℝ²`). -/
theorem isClampedCircularPlateSol_clampedCircularPlateDeflection (R : ℝ) {D : ℝ} (hD : D ≠ 0)
    (q : ℝ) : IsClampedCircularPlateSol R D q (clampedCircularPlateDeflection R D q) := by
  refine ⟨contDiff_clampedPlate R D q,
    fun x _ ↦ by rw [planarBiharmonic_clampedCircularPlateDeflection]; field_simp, fun x hx ↦ ?_⟩
  have hrad : x 0 ^ 2 + x 1 ^ 2 - R ^ 2 = 0 := by rw [← norm_sq_fin2, hx, sub_self]
  refine ⟨by rw [clampedCircularPlateDeflection_def, hrad]; ring, ?_⟩
  rw [fderiv_eq_zero_iff_planarPartial_eq_zero
    ((contDiff_clampedPlate (n := 1) R D q).differentiable one_ne_zero x),
    (planarPartial_clampedPlate R D q x).1, (planarPartial_clampedPlate R D q x).2, hrad]; simp
/-- Center deflection `w(0) = -(q R⁴) / (64 D)` of the clamped circular plate. -/
@[simp, grind =] theorem clampedCircularPlateDeflection_zero (R D q : ℝ) :
    clampedCircularPlateDeflection R D q 0 = -(q * R ^ 4) / (64 * D) := by
  simp [clampedCircularPlateDeflection]; ring
/-- Global extremum of `clampedCircularPlateDeflection` on `{x | ‖x‖ ≤ R}`. -/
theorem clampedCircularPlateDeflection_extremum_on_closedBall {R D q : ℝ}
    (hR : 0 ≤ R) (hD : 0 < D) (hq : 0 ≤ q) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ R) :
    clampedCircularPlateDeflection R D q 0 ≤ clampedCircularPlateDeflection R D q x ∧
      clampedCircularPlateDeflection R D q x ≤ 0 := by
  have hns : ‖x‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg hR])
  have hc : 0 ≤ q / (64 * D) := div_nonneg hq (by positivity)
  have hm := mul_le_mul_of_nonneg_left
    (show (‖x‖ ^ 2 - R ^ 2) ^ 2 ≤ R ^ 4 by nlinarith [sq_nonneg ‖x‖]) hc
  rw [clampedCircularPlateDeflection_zero, clampedCircularPlateDeflection_def, ← norm_sq_fin2,
    show -(q * R ^ 4) / (64 * D) = -(q / (64 * D)) * R ^ 4 by ring]
  exact ⟨by linarith, by linarith [mul_nonneg hc (sq_nonneg (‖x‖ ^ 2 - R ^ 2))]⟩

/-! ### Section 3: Simply Supported Sinusoidal Plate — Uniqueness, Discrepancy, and Repairs -/

/-- Closed planar rectangle `[a₁, b₁] × [a₂, b₂]` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectSet (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂}
/-- Open planar rectangle `(a₁, b₁) × (a₂, b₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectInterior (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂}
/-- Topological boundary `rectSet a₁ b₁ a₂ b₂ \ rectInterior a₁ b₁ a₂ b₂` of the rectangle. -/
def rectBoundary (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  rectSet a₁ b₁ a₂ b₂ \ rectInterior a₁ b₁ a₂ b₂
@[simp, grind =] theorem mem_rectSet_iff {a₁ b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectSet a₁ b₁ a₂ b₂ ↔ x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂ := Iff.rfl
@[simp, grind =] theorem mem_rectInterior_iff {a₁ b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectInterior a₁ b₁ a₂ b₂ ↔ x 0 ∈ Set.Ioo a₁ b₁ ∧ x 1 ∈ Set.Ioo a₂ b₂ := Iff.rfl
/-- Edge characterization of membership in `rectBoundary a₁ b₁ a₂ b₂`. -/
theorem mem_rectBoundary_iff {a₁ b₁ a₂ b₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ rectBoundary a₁ b₁ a₂ b₂ ↔
      x ∈ rectSet a₁ b₁ a₂ b₂ ∧ (x 0 = a₁ ∨ x 0 = b₁ ∨ x 1 = a₂ ∨ x 1 = b₂) := by
  simp only [rectBoundary, Set.mem_sdiff, mem_rectSet_iff, mem_rectInterior_iff, mem_Icc, mem_Ioo]
  refine ⟨fun ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, hnot⟩ ↦ ⟨⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩, ?_⟩,
    fun ⟨hx, hbd⟩ ↦ ⟨hx, fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ by rcases hbd with h | h | h | h <;> linarith⟩⟩
  rcases eq_or_lt_of_le ha₁ with h1 | h1; · exact Or.inl h1.symm
  rcases eq_or_lt_of_le hb₁ with h2 | h2; · exact Or.inr (Or.inl h2)
  rcases eq_or_lt_of_le ha₂ with h3 | h3; · exact Or.inr (Or.inr (Or.inl h3.symm))
  exact (eq_or_lt_of_le hb₂).elim (Or.inr ∘ Or.inr ∘ Or.inr) fun h4 ↦
    False.elim (hnot ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
/-- Classical `C⁴` solution predicate for a simply supported Kirchhoff–Love rectangular plate. -/
def IsSimplySupportedPlateSol (a₁ b₁ a₂ b₂ D : ℝ) (p w : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ 4 w ∧ (∀ x ∈ rectInterior a₁ b₁ a₂ b₂, D * planarBiharmonic w x = p x) ∧
    (∀ x ∈ rectBoundary a₁ b₁ a₂ b₂, w x = 0 ∧ planarLaplacian w x = 0)
@[simp, grind =] theorem isSimplySupportedPlateSol_iff (a₁ b₁ a₂ b₂ D : ℝ)
    (p w : EuclideanSpace ℝ (Fin 2) → ℝ) : IsSimplySupportedPlateSol a₁ b₁ a₂ b₂ D p w ↔
      ContDiff ℝ 4 w ∧ (∀ x ∈ rectInterior a₁ b₁ a₂ b₂, D * planarBiharmonic w x = p x) ∧
        (∀ x ∈ rectBoundary a₁ b₁ a₂ b₂, w x = 0 ∧ planarLaplacian w x = 0) := Iff.rfl
private lemma eq_zero_on_rectSet_of_eq_zero_on_rectInterior {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    (h : ∀ x ∈ rectInterior a₁ b₁ a₂ b₂, f x = 0) : ∀ x ∈ rectSet a₁ b₁ a₂ b₂, f x = 0 := by
  have h1d : ∀ (a b : ℝ), a < b → ∀ (g : ℝ → ℝ), Continuous g →
      (∀ t ∈ Set.Ioo a b, g t = 0) → ∀ t ∈ Set.Icc a b, g t = 0 := fun a b hab g hg h0 t ht ↦
    (closure_Ioo hab.ne ▸ closure_minimal h0 (isClosed_eq hg continuous_const) :
      Set.Icc a b ⊆ {s | g s = 0}) ht
  have hstep := fun x0 (hx0 : x0 ∈ Set.Icc a₁ b₁) x1 (hx1 : x1 ∈ Set.Ioo a₂ b₂) ↦ h1d a₁ b₁ ha₁ _
    (hf.comp (continuous_pair_toLp_fin2.comp (continuous_id.prodMk continuous_const)))
    (fun s hs ↦ h _ ⟨hs, hx1⟩) x0 hx0
  intro x hx; have heta : WithLp.toLp 2 ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
  rw [← heta]; exact h1d a₂ b₂ ha₂ _
    (hf.comp (continuous_pair_toLp_fin2.comp (continuous_const.prodMk continuous_id)))
    (fun t ht ↦ hstep (x 0) hx.1 t ht) (x 1) hx.2
private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hint : ∫ t in a..b, f t = 0) : ∀ t ∈ Set.Icc a b, f t = 0 := fun t ht ↦ by
  by_contra hne
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const hf.continuousOn (fun s hs ↦ h0 s (Set.Ioc_subset_Icc_self hs))
    ⟨t, ht, lt_of_le_of_ne (h0 t ht) (Ne.symm hne)⟩; simp [hint] at hlt
private lemma hasDerivAt_slice0 {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : Differentiable ℝ u)
    (s x1 : ℝ) : HasDerivAt (fun t ↦ u (WithLp.toLp 2 ![t, x1]))
      (planarPartial 0 u (WithLp.toLp 2 ![s, x1])) s := by
  rw [planarPartial_zero_eq]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (hu.differentiableAt.comp s ((contDiff_toLp_fin2 (n := 1) contDiff_id contDiff_const
    ).differentiable one_ne_zero s)).hasDerivAt
private lemma hasDerivAt_slice1 {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : Differentiable ℝ u)
    (x0 s : ℝ) : HasDerivAt (fun t ↦ u (WithLp.toLp 2 ![x0, t]))
      (planarPartial 1 u (WithLp.toLp 2 ![x0, s])) s := by
  rw [planarPartial_one_eq]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (hu.differentiableAt.comp s ((contDiff_toLp_fin2 (n := 1) contDiff_const contDiff_id
    ).differentiable one_ne_zero s)).hasDerivAt
private lemma ibp_deriv_sq_eq_neg {u du d2u : ℝ → ℝ} {a b : ℝ}
    (hu : Continuous u) (hdu : Continuous du) (hd2u : Continuous d2u)
    (hd1 : ∀ s, HasDerivAt u (du s) s) (hd2 : ∀ s, HasDerivAt du (d2u s) s)
    (hua : u a = 0) (hub : u b = 0) : (∫ s in a..b, du s ^ 2) = -(∫ s in a..b, u s * d2u s) := by
  have hprod : ∀ s, HasDerivAt (fun t ↦ u t * du t) (du s ^ 2 + u s * d2u s) s := fun s ↦
    ((hd1 s).mul (hd2 s)).congr_deriv (by ring)
  have hc1 : IntervalIntegrable (fun s ↦ du s ^ 2) volume a b := (hdu.pow 2).intervalIntegrable a b
  have hc2 : IntervalIntegrable (fun s ↦ u s * d2u s) volume a b :=
    (hu.mul hd2u).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprod s) (hc1.add hc2)
  rw [intervalIntegral.integral_add hc1 hc2, hua, hub] at hftc; linarith
/-- Dirichlet energy identity on `[a₁, b₁] × [a₂, b₂]` for harmonic functions vanishing on
`rectBoundary`. -/
theorem dirichlet_harmonic_energy_eq_zero {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂)
    {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 2 v)
    (h_lap : ∀ x ∈ rectInterior a₁ b₁ a₂ b₂, planarLaplacian v x = 0)
    (h_bc : ∀ x ∈ rectBoundary a₁ b₁ a₂ b₂, v x = 0) : ∫ x0 in a₁..b₁, ∫ x1 in a₂..b₂,
      (planarPartial 0 v (WithLp.toLp 2 ![x0, x1]) ^ 2 +
        planarPartial 1 v (WithLp.toLp 2 ![x0, x1]) ^ 2) = 0 := by
  let pt (x0 x1 : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x0, x1]
  have hdv : Differentiable ℝ v := hv.differentiable (by simp)
  have hp := fun i ↦ contDiff_planarPartial (n := 1) hv i
  have hp2 := fun i ↦ (contDiff_planarPartial (n := 0) (hp i) i).continuous
  have h_lap_cl := eq_zero_on_rectSet_of_eq_zero_on_rectInterior ha₁ ha₂
    (contDiff_planarLaplacian (n := 0) hv).continuous h_lap
  have hint_prod : ∀ {F : ℝ → ℝ → ℝ}, Continuous F.uncurry →
      IntegrableOn F.uncurry (Set.uIoc a₁ b₁ ×ˢ Set.uIoc a₂ b₂) := fun hF ↦
    (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  let F₀ : ℝ → ℝ → ℝ := fun x0 x1 ↦ planarPartial 0 v (pt x0 x1) ^ 2
  let F₁ : ℝ → ℝ → ℝ := fun x0 x1 ↦ planarPartial 1 v (pt x0 x1) ^ 2
  let G₀ : ℝ → ℝ → ℝ := fun x0 x1 ↦ v (pt x0 x1) * planarPartial 0 (planarPartial 0 v) (pt x0 x1)
  have hcF₀ : Continuous F₀.uncurry := ((hp 0).continuous.comp continuous_pair_toLp_fin2).pow 2
  have hcF₁ : Continuous F₁.uncurry := ((hp 1).continuous.comp continuous_pair_toLp_fin2).pow 2
  have hcG₀ : Continuous G₀.uncurry :=
    (hv.continuous.comp continuous_pair_toLp_fin2).mul ((hp2 0).comp continuous_pair_toLp_fin2)
  have hibp0 : ∀ x1 ∈ Set.Icc a₂ b₂,
      (∫ x0 in a₁..b₁, F₀ x0 x1) = -(∫ x0 in a₁..b₁, G₀ x0 x1) := fun x1 hx1 ↦ by
    have hca : Continuous (fun s ↦ pt s x1) :=
      continuous_pair_toLp_fin2.comp (continuous_id.prodMk continuous_const)
    exact ibp_deriv_sq_eq_neg (hv.continuous.comp hca) ((hp 0).continuous.comp hca)
      ((hp2 0).comp hca) (fun s ↦ hasDerivAt_slice0 hdv s x1)
      (fun s ↦ hasDerivAt_slice0 ((hp 0).differentiable one_ne_zero) s x1)
      (h_bc _ (mem_rectBoundary_iff.mpr ⟨⟨⟨le_rfl, ha₁.le⟩, hx1⟩, Or.inl rfl⟩))
      (h_bc _ (mem_rectBoundary_iff.mpr ⟨⟨⟨ha₁.le, le_rfl⟩, hx1⟩, Or.inr (Or.inl rfl)⟩))
  have hibp1 : ∀ x0 ∈ Set.Icc a₁ b₁,
      (∫ x1 in a₂..b₂, F₁ x0 x1) = ∫ x1 in a₂..b₂, G₀ x0 x1 := fun x0 hx0 ↦ by
    have hca : Continuous (fun s ↦ pt x0 s) :=
      continuous_pair_toLp_fin2.comp (continuous_const.prodMk continuous_id)
    have h1 : (∫ x1 in a₂..b₂, F₁ x0 x1) = -(∫ x1 in a₂..b₂,
        v (pt x0 x1) * planarPartial 1 (planarPartial 1 v) (pt x0 x1)) :=
      ibp_deriv_sq_eq_neg (hv.continuous.comp hca) ((hp 1).continuous.comp hca)
        ((hp2 1).comp hca) (fun s ↦ hasDerivAt_slice1 hdv x0 s)
        (fun s ↦ hasDerivAt_slice1 ((hp 1).differentiable one_ne_zero) x0 s)
        (h_bc _ (mem_rectBoundary_iff.mpr ⟨⟨hx0, ⟨le_rfl, ha₂.le⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩))
        (h_bc _ (mem_rectBoundary_iff.mpr ⟨⟨hx0, ⟨ha₂.le, le_rfl⟩⟩, Or.inr (Or.inr (Or.inr rfl))⟩))
    rw [h1, ← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun x1 hx1 ↦ ?_
    have hlap0 := h_lap_cl (pt x0 x1) ⟨hx0, (Set.uIcc_of_le ha₂.le) ▸ hx1⟩
    have hm := congrArg (v (pt x0 x1) * ·) hlap0; dsimp only [G₀, planarLaplacian] at hm ⊢; linarith
  have hp_int : ∀ {H : ℝ → ℝ → ℝ}, Continuous H.uncurry →
      IntervalIntegrable (fun x0 ↦ ∫ x1 in a₂..b₂, H x0 x1) volume a₁ b₁ := fun hH ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH a₂ b₂
      ).intervalIntegrable a₁ b₁
  have hsplit : (fun x0 ↦ ∫ x1 in a₂..b₂, (F₀ x0 x1 + F₁ x0 x1)) =
      fun x0 ↦ (∫ x1 in a₂..b₂, F₀ x0 x1) + (∫ x1 in a₂..b₂, F₁ x0 x1) := funext fun _ ↦
    intervalIntegral.integral_add
      ((hcF₀.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a₂ b₂)
      ((hcF₁.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a₂ b₂)
  change (∫ x0 in a₁..b₁, ∫ x1 in a₂..b₂, (F₀ x0 x1 + F₁ x0 x1)) = 0
  rw [hsplit, intervalIntegral.integral_add (hp_int hcF₀) (hp_int hcF₁),
    intervalIntegral_intervalIntegral_swap (hint_prod hcF₀),
    intervalIntegral.integral_congr fun x1 hx1 ↦ hibp0 x1 ((Set.uIcc_of_le ha₂.le) ▸ hx1),
    intervalIntegral.integral_neg, ← intervalIntegral_intervalIntegral_swap (hint_prod hcG₀),
    intervalIntegral.integral_congr fun x0 hx0 ↦ hibp1 x0 ((Set.uIcc_of_le ha₁.le) ▸ hx0),
    neg_add_cancel]
/-- Two-dimensional Dirichlet harmonic uniqueness on `[a₁, b₁] × [a₂, b₂]`. -/
theorem eq_zero_on_rectSet_of_harmonic_dirichlet {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 2 v)
    (h_lap : ∀ x ∈ rectInterior a₁ b₁ a₂ b₂, planarLaplacian v x = 0)
    (h_bc : ∀ x ∈ rectBoundary a₁ b₁ a₂ b₂, v x = 0) : ∀ x ∈ rectSet a₁ b₁ a₂ b₂, v x = 0 := by
  let pt (x0 x1 : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x0, x1]
  have henergy := dirichlet_harmonic_energy_eq_zero ha₁ ha₂ hv h_lap h_bc
  have hc_p0 := (contDiff_planarPartial (n := 1) hv 0).continuous
  let E : ℝ → ℝ → ℝ := fun x0 x1 ↦ planarPartial 0 v (pt x0 x1) ^ 2 +
    planarPartial 1 v (pt x0 x1) ^ 2
  have hcE : Continuous E.uncurry := ((hc_p0.comp continuous_pair_toLp_fin2).pow 2).add
    (((contDiff_planarPartial (n := 1) hv 1).continuous.comp continuous_pair_toLp_fin2).pow 2)
  have houter := eq_zero_on_Icc_of_intervalIntegral_eq_zero ha₁
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcE a₂ b₂)
    (fun _ _ ↦ intervalIntegral.integral_nonneg ha₂.le fun _ _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)) henergy
  have hp0_zero : ∀ x0 ∈ Set.Icc a₁ b₁, ∀ x1 ∈ Set.Icc a₂ b₂,
      planarPartial 0 v (pt x0 x1) = 0 := fun x0 hx0 x1 hx1 ↦ by
    have hE0 : E x0 x1 = 0 := eq_zero_on_Icc_of_intervalIntegral_eq_zero ha₂
      (hcE.comp (continuous_const.prodMk continuous_id))
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (houter x0 hx0) x1 hx1
    dsimp only [E] at hE0
    nlinarith [sq_nonneg (planarPartial 0 v (pt x0 x1)), sq_nonneg (planarPartial 1 v (pt x0 x1))]
  intro x hx; have heta : pt (x 0) (x 1) = x := by ext i; fin_cases i <;> rfl
  have hca : Continuous (fun s ↦ pt s (x 1)) :=
    continuous_pair_toLp_fin2.comp (continuous_id.prodMk continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_slice0 (hv.differentiable (by simp)) s (x 1))
    ((hc_p0.comp hca).intervalIntegrable a₁ (x 0))
  have hint0 : (∫ s in a₁..(x 0), planarPartial 0 v (pt s (x 1))) = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hx.1.1] at hs; exact hp0_zero s ⟨hs.1, hs.2.trans hx.1.2⟩ (x 1) hx.2
  have hva : v (pt a₁ (x 1)) = 0 :=
    h_bc _ (mem_rectBoundary_iff.mpr ⟨⟨⟨le_rfl, ha₁.le⟩, hx.2⟩, Or.inl rfl⟩); rw [← heta]; linarith
/-- Uniqueness of classical solutions to `IsSimplySupportedPlateSol` on `[a₁, b₁] × [a₂, b₂]`. -/
theorem eq_on_rectSet_of_isSimplySupportedPlateSol {a₁ b₁ a₂ b₂ D : ℝ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) (hD : D ≠ 0) {p w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw₁ : IsSimplySupportedPlateSol a₁ b₁ a₂ b₂ D p w₁)
    (hw₂ : IsSimplySupportedPlateSol a₁ b₁ a₂ b₂ D p w₂) :
    ∀ x ∈ rectSet a₁ b₁ a₂ b₂, w₁ x = w₂ x := by
  let u := w₁ - w₂; have hu4 : ContDiff ℝ 4 u := hw₁.1.sub hw₂.1
  have hlap_zero := eq_zero_on_rectSet_of_harmonic_dirichlet ha₁ ha₂
    (contDiff_planarLaplacian (n := 2) hu4)
    (fun x hx ↦ by
      change planarBiharmonic (w₁ - w₂) x = 0; rw [planarBiharmonic_sub hw₁.1 hw₂.1, Pi.sub_apply]
      exact sub_eq_zero.mpr (mul_left_cancel₀ hD ((hw₁.2.1 x hx).trans (hw₂.2.1 x hx).symm)))
    (fun x hx ↦ by rw [planarLaplacian_sub (hw₁.1.of_le (by norm_num)) (hw₂.1.of_le (by norm_num)),
      Pi.sub_apply, (hw₁.2.2 x hx).2, (hw₂.2.2 x hx).2, sub_zero])
  exact fun x hx ↦ sub_eq_zero.mp (eq_zero_on_rectSet_of_harmonic_dirichlet ha₁ ha₂
    (hu4.of_le (by norm_num))
    (fun y hy ↦ hlap_zero y ⟨Set.Ioo_subset_Icc_self hy.1, Set.Ioo_subset_Icc_self hy.2⟩)
    (fun y hy ↦ by simp [u, (hw₁.2.2 y hy).1, (hw₂.2.2 y hy).1]) x hx)
/-- Mixed sinusoidal pressure loading `p₀ sin(π X / L) cos(π Y / L)`. -/
noncomputable def paperSinCosLoad (L p0 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p0 * Real.sin (Real.pi * x 0 / L) * Real.cos (Real.pi * x 1 / L)
theorem paperSinCosLoad_def (L p0 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : paperSinCosLoad L p0 x =
    p0 * Real.sin (Real.pi * x 0 / L) * Real.cos (Real.pi * x 1 / L) := by rfl
/-- Navier maximum center deflection `w_max = p₀ L⁴ / (4 π⁴ D)`. -/
noncomputable def navierMaxDeflection (p0 L D : ℝ) : ℝ := p0 * L ^ 4 / (4 * Real.pi ^ 4 * D)
theorem navierMaxDeflection_def (p0 L D : ℝ) :
    navierMaxDeflection p0 L D = p0 * L ^ 4 / (4 * Real.pi ^ 4 * D) := by rfl
/-- Strict positivity of `navierMaxDeflection p0 L D` for `0 < p0`, `0 < L`, and `0 < D`. -/
theorem navierMaxDeflection_pos {p0 L D : ℝ} (hp0 : 0 < p0) (hL : 0 < L) (hD : 0 < D) :
    0 < navierMaxDeflection p0 L D := by
  have hpi : 0 < Real.pi := Real.pi_pos; rw [navierMaxDeflection_def]; positivity
/-- On `(0, L) × (0, L)` with `0 < L`, `0 < D`, and `0 < p0`, reflection antisymmetry `Y ↦ L - Y`
forces every solution `w` under `paperSinCosLoad L p0` to satisfy `w(L / 2, L / 2) = 0`. -/
theorem paperSinCosLoad_center_discrepancy {L D p0 : ℝ}
    (hL : 0 < L) (hD : 0 < D) (hp0 : 0 < p0) {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : IsSimplySupportedPlateSol 0 L 0 L D (paperSinCosLoad L p0) w) :
    (∀ x ∈ rectSet 0 L 0 L, w (WithLp.toLp 2 ![x 0, L - x 1]) = -w x) ∧
      w (WithLp.toLp 2 ![L / 2, L / 2]) = 0 ∧
      w (WithLp.toLp 2 ![L / 2, L / 2]) ≠ navierMaxDeflection p0 L D := by
  let rf (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, L - x 1]
  let w' : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -w (rf x)
  have h0 : ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
      planarPartial 0 (fun y ↦ v (rf y)) = fun y ↦ planarPartial 0 v (rf y) := fun v ↦
    funext fun y ↦ by rw [planarPartial_zero_eq, planarPartial_zero_eq]; rfl
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ,
      planarPartial 1 (fun y ↦ v (rf y)) = fun y ↦ -planarPartial 1 v (rf y) := fun v ↦
    funext fun y ↦ by rw [planarPartial_one_eq, planarPartial_one_eq]; exact
      deriv_comp_const_sub (f := fun s ↦ v (WithLp.toLp 2 ![y 0, s])) L (y 1)
  have hlap_neg : ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      planarLaplacian (fun x ↦ -u (rf x)) = fun x ↦ -planarLaplacian u (rf x) := fun u ↦ by
    ext x; change planarLaplacian (-(fun y ↦ u (rf y))) x = _; rw [planarLaplacian_neg,
      Pi.neg_apply, planarLaplacian_apply, h0 u, h0 (planarPartial 0 u), h1 u]; congr 1
    change _ + planarPartial 1 (-(fun y ↦ planarPartial 1 u (rf y))) x = _
    rw [planarPartial_neg, Pi.neg_apply, h1 (planarPartial 1 u), neg_neg, ← planarLaplacian_apply]
  have hw'_sol : IsSimplySupportedPlateSol 0 L 0 L D (paperSinCosLoad L p0) w' := by
    refine ⟨(hw.1.comp (contDiff_toLp_fin2 (contDiff_coord_fin2 0)
      (contDiff_const.sub (contDiff_coord_fin2 1)))).neg, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hin : rf x ∈ rectInterior 0 L 0 L := ⟨hx.1, ⟨by simp [rf]; linarith [hx.2.2],
        by simp [rf]; linarith [hx.2.1]⟩⟩
      change D * planarLaplacian (planarLaplacian w') x = _
      rw [hlap_neg w, hlap_neg (planarLaplacian w), ← planarBiharmonic_def, mul_neg, hw.2.1 _ hin]
      simp only [rf, paperSinCosLoad_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        show Real.pi * (L - x 1) / L = Real.pi - Real.pi * x 1 / L by field_simp [hL.ne'],
        Real.cos_pi_sub]; ring
    · rw [mem_rectBoundary_iff] at hx; have hbd : rf x ∈ rectBoundary 0 L 0 L := by
        rw [mem_rectBoundary_iff]; simp only [rf, mem_rectSet_iff, Set.mem_Icc,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨⟨hx.1.1, ⟨by linarith [hx.1.2.2], by linarith [hx.1.2.1]⟩⟩, ?_⟩
        rcases hx.2 with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr (Or.inr (by linarith)));
          exact Or.inr (Or.inr (Or.inl (by linarith)))]
      exact ⟨by simp [w', (hw.2.2 _ hbd).1],
        by rw [congr_fun (hlap_neg w) x, (hw.2.2 _ hbd).2, neg_zero]⟩
  have heq := eq_on_rectSet_of_isSimplySupportedPlateSol hL hL hD.ne' hw'_sol hw
  have hanti : ∀ x ∈ rectSet 0 L 0 L, w (rf x) = -w x := fun x hx ↦ by
    have h1 := heq x hx; dsimp only [w'] at h1; linarith
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L / 2, L / 2]
  have hc_anti := hanti c ⟨⟨by simp [c]; linarith, by simp [c]; linarith⟩,
    ⟨by simp [c]; linarith, by simp [c]; linarith⟩⟩
  rw [show rf c = c by ext i; fin_cases i <;> simp [rf, c]; ring] at hc_anti
  exact ⟨hanti, by linarith, by linarith [navierMaxDeflection_pos hp0 hL hD]⟩
/-- Sinusoidal-plate discrepancy at `h = 0.375`, `E = 4.8 × 10⁵`, `ν = 0.38`, `p₀ = 10⁻³`,
`L = 250`. -/
theorem paperSinCosLoad_benchmark_discrepancy {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : IsSimplySupportedPlateSol 0 250 0 250
      (flexuralRigidity ((48 / 10) * 10 ^ 5) (375 / 1000) (38 / 100))
      (paperSinCosLoad 250 (10 ^ (-3 : ℤ))) w) : w (WithLp.toLp 2 ![250 / 2, 250 / 2]) = 0 ∧
      w (WithLp.toLp 2 ![250 / 2, 250 / 2]) ≠ navierMaxDeflection (10 ^ (-3 : ℤ)) 250
        (flexuralRigidity ((48 / 10) * 10 ^ 5) (375 / 1000) (38 / 100)) :=
  (paperSinCosLoad_center_discrepancy (by norm_num)
    (flexuralRigidity_pos (by norm_num) (by norm_num) (by norm_num)) (by norm_num) hw).2
/-- Repaired Navier deflection on the centered square `(0, L) × (-L / 2, L / 2)`. -/
noncomputable def navierCenteredSol (p0 L D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  navierMaxDeflection p0 L D * Real.sin (Real.pi * x 0 / L) * Real.cos (Real.pi * x 1 / L)
theorem navierCenteredSol_def (p0 L D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    navierCenteredSol p0 L D x = navierMaxDeflection p0 L D * Real.sin (Real.pi * x 0 / L) *
      Real.cos (Real.pi * x 1 / L) := by rfl
/-- Shifted sinusoidal pressure loading `p₀ sin(π X / L) sin(π Y / L)` on `(0, L) × (0, L)`. -/
noncomputable def navierShiftedLoad (L p0 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p0 * Real.sin (Real.pi * x 0 / L) * Real.sin (Real.pi * x 1 / L)
theorem navierShiftedLoad_def (L p0 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : navierShiftedLoad L p0 x =
    p0 * Real.sin (Real.pi * x 0 / L) * Real.sin (Real.pi * x 1 / L) := by rfl
/-- Repaired Navier deflection on `(0, L) × (0, L)` under `navierShiftedLoad L p0`. -/
noncomputable def navierShiftedSol (p0 L D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  navierMaxDeflection p0 L D * Real.sin (Real.pi * x 0 / L) * Real.sin (Real.pi * x 1 / L)
theorem navierShiftedSol_def (p0 L D : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    navierShiftedSol p0 L D x = navierMaxDeflection p0 L D * Real.sin (Real.pi * x 0 / L) *
      Real.sin (Real.pi * x 1 / L) := by rfl
private lemma deriv_deriv_sin_freq (k t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.sin (k * s))) t = -k ^ 2 * Real.sin (k * t) := by
  have hd1 : deriv (fun s : ℝ ↦ Real.sin (k * s)) = fun s : ℝ ↦ k * Real.cos (k * s) :=
    funext fun s ↦ ((((hasDerivAt_id' s).const_mul k).sin).congr_deriv (by ring)).deriv
  rw [hd1]; exact (((((hasDerivAt_id' t).const_mul k).cos).const_mul k).congr_deriv (by ring)).deriv
private lemma navier_mode_sol {g : ℝ → ℝ} (hg_c4 : ContDiff ℝ 4 g)
    (hg2 : ∀ k t : ℝ, deriv (deriv (fun s : ℝ ↦ g (k * s))) t = -k ^ 2 * g (k * t))
    {a₂ b₂ p0 L D : ℝ} (hL : L ≠ 0) (hD : D ≠ 0)
    (hga : g (Real.pi * a₂ / L) = 0) (hgb : g (Real.pi * b₂ / L) = 0) :
    IsSimplySupportedPlateSol 0 L a₂ b₂ D
      (fun x ↦ p0 * Real.sin (Real.pi * x 0 / L) * g (Real.pi * x 1 / L))
      (fun x ↦ navierMaxDeflection p0 L D * Real.sin (Real.pi * x 0 / L) *
        g (Real.pi * x 1 / L)) := by
  let k := Real.pi / L
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    navierMaxDeflection p0 L D * Real.sin (Real.pi * x 0 / L) * g (Real.pi * x 1 / L)
  have hlap : planarLaplacian u = fun x ↦ -(2 * k ^ 2) * u x := by
    have hr : u = fun y ↦ navierMaxDeflection p0 L D * Real.sin (k * y 0) * g (k * y 1) := by
      ext y; simp [u, k, div_mul_eq_mul_div]
    ext x; rw [hr, planarLaplacian_separable _ (fun s ↦ Real.sin (k * s)) (fun s ↦ g (k * s)),
      deriv_deriv_sin_freq, hg2]; simp [k, div_mul_eq_mul_div]; ring
  have hbi : ∀ x, planarBiharmonic u x = 4 * k ^ 4 * u x := fun x ↦ by
    change planarLaplacian (planarLaplacian u) x = _; rw [hlap]
    change planarLaplacian ((-(2 * k ^ 2)) • u) x = _
    rw [planarLaplacian_const_smul, hlap]; simp; ring
  refine ⟨(contDiff_const.mul (Real.contDiff_sin.comp
      ((contDiff_const.mul (contDiff_coord_fin2 0)).div_const L))).mul
      (hg_c4.comp ((contDiff_const.mul (contDiff_coord_fin2 1)).div_const L)),
    fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hbi x]; dsimp only [u, k]; rw [navierMaxDeflection_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp
  · rw [mem_rectBoundary_iff] at hx; have hang : Real.pi * L / L = Real.pi := by field_simp [hL]
    have hz : u x = 0 := by
      rcases hx.2 with h | h | h | h <;> simp [u, h, hang, Real.sin_pi, hga, hgb]
    exact ⟨hz, by rw [congr_fun hlap x, hz, mul_zero]⟩
private lemma navier_mode_bounds {g : ℝ → ℝ} {a₂ b₂ p0 L D : ℝ}
    (hp0 : 0 ≤ p0) (hL : 0 < L) (hD : 0 < D)
    (hg0 : ∀ y ∈ Set.Icc a₂ b₂, 0 ≤ g (Real.pi * y / L)) (hg1 : ∀ t, g t ≤ 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ rectSet 0 L a₂ b₂) :
    0 ≤ navierMaxDeflection p0 L D * Real.sin (Real.pi * x 0 / L) * g (Real.pi * x 1 / L) ∧
      navierMaxDeflection p0 L D * Real.sin (Real.pi * x 0 / L) * g (Real.pi * x 1 / L) ≤
        navierMaxDeflection p0 L D := by
  have hmax : 0 ≤ navierMaxDeflection p0 L D := by
    have hpi : 0 < Real.pi := Real.pi_pos; rw [navierMaxDeflection_def]; positivity
  have hsin := Real.sin_nonneg_of_mem_Icc ⟨div_nonneg (mul_nonneg Real.pi_pos.le hx.1.1) hL.le,
    (div_le_iff₀ hL).mpr (mul_le_mul_of_nonneg_left hx.1.2 Real.pi_pos.le)⟩
  have hprod : Real.sin (Real.pi * x 0 / L) * g (Real.pi * x 1 / L) ≤ 1 := by
    simpa using mul_le_mul (Real.sin_le_one _) (hg1 _) (hg0 _ hx.2) zero_le_one
  rw [mul_assoc]; exact ⟨mul_nonneg hmax (mul_nonneg hsin (hg0 _ hx.2)),
    mul_le_of_le_one_right hmax hprod⟩
/-- First repaired Navier theorem: on `(0, L) × (-L / 2, L / 2)` (`L ≠ 0`, `D ≠ 0`),
`navierCenteredSol p0 L D` solves `IsSimplySupportedPlateSol` with load `paperSinCosLoad L p0`. -/
theorem isSimplySupportedPlateSol_navierCenteredSol (p0 : ℝ) {L D : ℝ}
    (hL : L ≠ 0) (hD : D ≠ 0) : IsSimplySupportedPlateSol 0 L (-L / 2) (L / 2) D
      (paperSinCosLoad L p0) (navierCenteredSol p0 L D) := by
  have hdc : ∀ k t : ℝ,
      deriv (deriv (fun s : ℝ ↦ Real.cos (k * s))) t = -k ^ 2 * Real.cos (k * t) := fun k t ↦ by
    rw [show deriv (fun s : ℝ ↦ Real.cos (k * s)) = fun s ↦ -k * Real.sin (k * s) from
      funext fun s ↦ ((((hasDerivAt_id' s).const_mul k).cos).congr_deriv (by ring)).deriv]
    exact (((((hasDerivAt_id' t).const_mul k).sin).const_mul (-k)).congr_deriv (by ring)).deriv
  exact navier_mode_sol Real.contDiff_cos hdc hL hD
    (by rw [show Real.pi * (-L / 2) / L = -(Real.pi / 2) by field_simp [hL], Real.cos_neg,
      Real.cos_pi_div_two])
    (by rw [show Real.pi * (L / 2) / L = Real.pi / 2 by field_simp [hL], Real.cos_pi_div_two])
/-- Uniqueness and sharp maximum deflection `navierMaxDeflection p0 L D` at `(L / 2, 0)` for the
centered Navier plate on `rectSet 0 L (-L / 2) (L / 2)`. -/
theorem eq_navierCenteredSol_of_isSimplySupportedPlateSol {p0 L D : ℝ}
    (hp0 : 0 ≤ p0) (hL : 0 < L) (hD : 0 < D) :
    (∀ w, IsSimplySupportedPlateSol 0 L (-L / 2) (L / 2) D (paperSinCosLoad L p0) w →
        ∀ x ∈ rectSet 0 L (-L / 2) (L / 2), w x = navierCenteredSol p0 L D x) ∧
      (∀ x ∈ rectSet 0 L (-L / 2) (L / 2),
        0 ≤ navierCenteredSol p0 L D x ∧ navierCenteredSol p0 L D x ≤ navierMaxDeflection p0 L D) ∧
      (WithLp.toLp 2 ![L / 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ rectSet 0 L (-L / 2) (L / 2) ∧
      navierCenteredSol p0 L D (WithLp.toLp 2 ![L / 2, 0]) = navierMaxDeflection p0 L D :=
  ⟨fun w hw ↦ eq_on_rectSet_of_isSimplySupportedPlateSol hL (by linarith) hD.ne' hw
    (isSimplySupportedPlateSol_navierCenteredSol p0 hL.ne' hD.ne'),
    fun _ hx ↦ navier_mode_bounds hp0 hL hD (fun y hy ↦ Real.cos_nonneg_of_mem_Icc
      ⟨(le_div_iff₀ hL).mpr (by linarith [mul_le_mul_of_nonneg_left hy.1 Real.pi_pos.le]),
        (div_le_iff₀ hL).mpr (by linarith [mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le])⟩)
      Real.cos_le_one hx,
    ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩,
    by simp [navierCenteredSol, show Real.pi * (L / 2) / L = Real.pi / 2 by field_simp [hL.ne'],
      Real.sin_pi_div_two]⟩
/-- Second repaired Navier theorem: on `(0, L) × (0, L)` (`L ≠ 0`, `D ≠ 0`) under
`navierShiftedLoad L p0`, `navierShiftedSol p0 L D` solves `IsSimplySupportedPlateSol`. -/
theorem isSimplySupportedPlateSol_navierShiftedSol (p0 : ℝ) {L D : ℝ} (hL : L ≠ 0) (hD : D ≠ 0) :
    IsSimplySupportedPlateSol 0 L 0 L D (navierShiftedLoad L p0) (navierShiftedSol p0 L D) := by
  have hb : Real.sin (Real.pi * L / L) = 0 := by
    rw [show Real.pi * L / L = Real.pi by field_simp [hL], Real.sin_pi]
  exact navier_mode_sol Real.contDiff_sin deriv_deriv_sin_freq hL hD (by simp) hb
/-- Uniqueness and sharp maximum deflection `navierMaxDeflection p0 L D` at `(L / 2, L / 2)` for the
shifted Navier plate on `rectSet 0 L 0 L`. -/
theorem eq_navierShiftedSol_of_isSimplySupportedPlateSol {p0 L D : ℝ}
    (hp0 : 0 ≤ p0) (hL : 0 < L) (hD : 0 < D) :
    (∀ w, IsSimplySupportedPlateSol 0 L 0 L D (navierShiftedLoad L p0) w →
        ∀ x ∈ rectSet 0 L 0 L, w x = navierShiftedSol p0 L D x) ∧ (∀ x ∈ rectSet 0 L 0 L,
        0 ≤ navierShiftedSol p0 L D x ∧ navierShiftedSol p0 L D x ≤ navierMaxDeflection p0 L D) ∧
      (WithLp.toLp 2 ![L / 2, L / 2] : EuclideanSpace ℝ (Fin 2)) ∈ rectSet 0 L 0 L ∧
      navierShiftedSol p0 L D (WithLp.toLp 2 ![L / 2, L / 2]) = navierMaxDeflection p0 L D :=
  ⟨fun w hw ↦ eq_on_rectSet_of_isSimplySupportedPlateSol hL hL hD.ne' hw
    (isSimplySupportedPlateSol_navierShiftedSol p0 hL.ne' hD.ne'),
    fun _ hx ↦ navier_mode_bounds hp0 hL hD (fun y hy ↦ Real.sin_nonneg_of_mem_Icc
      ⟨div_nonneg (mul_nonneg Real.pi_pos.le hy.1) hL.le,
        (div_le_iff₀ hL).mpr (mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le)⟩) Real.sin_le_one hx,
    ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩,
    by simp [navierShiftedSol, show Real.pi * (L / 2) / L = Real.pi / 2 by field_simp [hL.ne'],
      Real.sin_pi_div_two]⟩

/-! ### Section 4: Pure-Bending Euler–Bernoulli Beam, Follower-Force Couple, and `U_Norm` -/

/-- Rectangular beam second moment of area `I = b h³ / 12`. -/
noncomputable def beamSecondMoment (b h : ℝ) : ℝ := b * h ^ 3 / 12
theorem beamSecondMoment_def (b h : ℝ) : beamSecondMoment b h = b * h ^ 3 / 12 := by rfl
/-- Positivity of `beamSecondMoment b h` for `0 < b` and `0 < h`. -/
theorem beamSecondMoment_pos {b h : ℝ} (hb : 0 < b) (hh : 0 < h) : 0 < beamSecondMoment b h := by
  rw [beamSecondMoment_def]; positivity
/-- Classical Euler–Bernoulli bending moment `M = E I / ρ`. -/
noncomputable def eulerBernoulliMoment (E I rho : ℝ) : ℝ := E * I / rho
theorem eulerBernoulliMoment_def (E I rho : ℝ) :
    eulerBernoulliMoment E I rho = E * I / rho := by rfl
@[simp, grind =] theorem eulerBernoulliMoment_div (E I L theta : ℝ) :
    eulerBernoulliMoment E I (L / theta) = E * I * theta / L := by
  rw [eulerBernoulliMoment_def, div_div_eq_mul_div]
/-- For `L ≠ 0` and `theta ≠ 0`, `L / theta` is nonzero and produces moment `E * I * theta / L`. -/
theorem eulerBernoulliMoment_arc {E I L theta : ℝ} (hL : L ≠ 0) (htheta : theta ≠ 0) :
    L / theta ≠ 0 ∧ eulerBernoulliMoment E I (L / theta) = E * I * theta / L :=
  ⟨div_ne_zero hL htheta, eulerBernoulliMoment_div E I L theta⟩
/-- Deformed circular-arc midsurface parameterization `(s, y) ↦ x(s, y)`. -/
noncomputable def pureBendingArc (L theta s y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if theta = 0 then WithLp.toLp 2 ![s, y, 0] else WithLp.toLp 2
    ![(L / theta) * Real.sin (theta * s / L), y, (L / theta) * (1 - Real.cos (theta * s / L))]
theorem pureBendingArc_def (L theta s y : ℝ) :
    pureBendingArc L theta s y = if theta = 0 then WithLp.toLp 2 ![s, y, 0]
      else WithLp.toLp 2 ![(L / theta) * Real.sin (theta * s / L), y,
        (L / theta) * (1 - Real.cos (theta * s / L))] := by rfl
/-- Clamped position boundary condition at `s = 0`. -/
@[simp, grind =] theorem pureBendingArc_zero_s (L theta y : ℝ) :
    pureBendingArc L theta 0 y = WithLp.toLp 2 ![0, y, 0] := by
  by_cases h : theta = 0 <;> simp [pureBendingArc, h]
/-- Explicit unit tangent vector `(cos(θ s / L), 0, sin(θ s / L))` of `pureBendingArc`. -/
theorem deriv_pureBendingArc {L : ℝ} (hL : L ≠ 0) (theta s y : ℝ) :
    deriv (fun t ↦ pureBendingArc L theta t y) s =
      WithLp.toLp 2 ![Real.cos (theta * s / L), 0, Real.sin (theta * s / L)] := by
  suffices HasDerivAt (fun t ↦ pureBendingArc L theta t y)
      (WithLp.toLp 2 ![Real.cos (theta * s / L), 0, Real.sin (theta * s / L)]) s from this.deriv
  by_cases htheta : theta = 0
  · subst htheta; simp only [pureBendingArc, ↓reduceIte, zero_mul, zero_div, Real.cos_zero,
      Real.sin_zero]
    exact hasDerivAt_toLp_fin3 (hasDerivAt_id s) (hasDerivAt_const s y) (hasDerivAt_const s 0)
  · rw [show (fun t ↦ pureBendingArc L theta t y) = fun t ↦ WithLp.toLp 2
      ![(L / theta) * Real.sin (theta * t / L), y, (L / theta) * (1 - Real.cos (theta * t / L))] by
        ext t; simp [pureBendingArc, htheta] ]
    have hlin : HasDerivAt (fun t : ℝ ↦ theta * t / L) (theta / L) s :=
      (((hasDerivAt_id s).const_mul theta).div_const L).congr_deriv (by ring)
    exact hasDerivAt_toLp_fin3
      ((hlin.sin.const_mul (L / theta)).congr_deriv (by field_simp [hL, htheta]))
      (hasDerivAt_const s y)
      (((hlin.cos.const_sub 1).const_mul (L / theta)).congr_deriv (by field_simp [hL, htheta]))
/-- Clamped tangent boundary condition at `s = 0` (`L ≠ 0`). -/
theorem deriv_pureBendingArc_zero {L : ℝ} (hL : L ≠ 0) (theta y : ℝ) :
    deriv (fun t ↦ pureBendingArc L theta t y) 0 = WithLp.toLp 2 ![1, 0, 0] := by
  simp [deriv_pureBendingArc hL]
/-- Exact arc-length inextensibility `‖∂_s x(s, y)‖ = 1` of `pureBendingArc`. -/
theorem norm_deriv_pureBendingArc {L : ℝ} (hL : L ≠ 0) (theta s y : ℝ) :
    ‖deriv (fun t ↦ pureBendingArc L theta t y) s‖ = 1 := by
  rw [deriv_pureBendingArc hL]; let tau : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![Real.cos (theta * s / L), 0, Real.sin (theta * s / L)]
  have hsq : ‖tau‖ ^ 2 = 1 := by
    rw [toLp_fin3_norm_sq]; linarith [Real.sin_sq_add_cos_sq (theta * s / L)]
  nlinarith [norm_nonneg tau]
/-- Constant curvature `‖∂_s² x(s, y)‖ = |theta| / L` of `pureBendingArc` for `0 < L`. -/
theorem norm_deriv_deriv_pureBendingArc {L : ℝ} (hL : 0 < L) (theta s y : ℝ) :
    ‖deriv (deriv fun t ↦ pureBendingArc L theta t y) s‖ = |theta| / L := by
  let kap : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
    ![-(theta / L) * Real.sin (theta * s / L), 0, (theta / L) * Real.cos (theta * s / L)]
  have hd2 : deriv (deriv fun t ↦ pureBendingArc L theta t y) s = kap := by
    rw [funext fun t ↦ deriv_pureBendingArc hL.ne' theta t y]
    have hlin : HasDerivAt (fun t : ℝ ↦ theta * t / L) (theta / L) s :=
      (((hasDerivAt_id s).const_mul theta).div_const L).congr_deriv (by ring)
    exact (hasDerivAt_toLp_fin3 (hlin.cos.congr_deriv (by ring)) (hasDerivAt_const s 0)
      (hlin.sin.congr_deriv (by ring))).deriv
  have hsq : ‖kap‖ ^ 2 = (|theta| / L) ^ 2 := by
    rw [toLp_fin3_norm_sq, div_pow, sq_abs, ← div_pow,
      show (-(theta / L) * Real.sin (theta * s / L)) ^ 2 + 0 ^ 2 +
        (theta / L * Real.cos (theta * s / L)) ^ 2 =
        (theta / L) ^ 2 * (Real.sin (theta * s / L) ^ 2 + Real.cos (theta * s / L) ^ 2) by ring,
      Real.sin_sq_add_cos_sq, mul_one]
  rw [hd2]; nlinarith [div_nonneg (abs_nonneg theta) hL.le, norm_nonneg kap]
/-- Follower-force couple magnitude `F = E I θ / (L d)`. -/
noncomputable def followerForceMag (E I theta L d : ℝ) : ℝ := E * I * theta / (L * d)
theorem followerForceMag_def (E I theta L d : ℝ) :
    followerForceMag E I theta L d = E * I * theta / (L * d) := by rfl
/-- Three-dimensional follower force vector `(-F sin θ, 0, -F cos θ)`. -/
noncomputable def followerForceVec (F theta : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-F * Real.sin theta, 0, -F * Real.cos theta]
theorem followerForceVec_def (F theta : ℝ) : followerForceVec F theta =
    WithLp.toLp 2 ![-F * Real.sin theta, 0, -F * Real.cos theta] := by rfl
/-- Per-row areal body force magnitude `F_b = F / (b ΔX)`. -/
noncomputable def followerRowBodyForce (F b dx : ℝ) : ℝ := F / (b * dx)
theorem followerRowBodyForce_def (F b dx : ℝ) : followerRowBodyForce F b dx = F / (b * dx) := by rfl
/-- Net force cancellation of the opposing follower-force couple. -/
theorem followerForceVec_couple_sum_zero (F theta : ℝ) :
    followerForceVec F theta + (-followerForceVec F theta) = 0 :=
  add_neg_cancel (followerForceVec F theta)
/-- Euclidean norm `‖followerForceVec F theta‖ = |F|`. -/
@[simp, grind =] theorem norm_followerForceVec (F theta : ℝ) :
    ‖followerForceVec F theta‖ = |F| := by
  have hsq : ‖followerForceVec F theta‖ ^ 2 = |F| ^ 2 := by
    rw [followerForceVec_def, toLp_fin3_norm_sq, sq_abs,
      show (-F * Real.sin theta) ^ 2 + 0 ^ 2 + (-F * Real.cos theta) ^ 2 =
        F ^ 2 * (Real.sin theta ^ 2 + Real.cos theta ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [norm_nonneg (followerForceVec F theta), abs_nonneg F]
/-- Nodal force recovery `followerRowBodyForce F b dx * (b * dx) = F` for `b ≠ 0`, `dx ≠ 0`. -/
theorem followerRowBodyForce_mul_area {F b dx : ℝ} (hb : b ≠ 0) (hdx : dx ≠ 0) :
    followerRowBodyForce F b dx * (b * dx) = F := div_mul_cancel₀ F (mul_ne_zero hb hdx)
/-- Exact bending moment `E * I * theta / L` of the follower-force couple. -/
theorem norm_followerForceVec_couple_moment {E I theta L d : ℝ}
    (hE : 0 ≤ E) (hI : 0 ≤ I) (htheta : 0 ≤ theta) (hL : 0 < L) (hd : 0 < d) :
    followerForceMag E I theta L d * d = E * I * theta / L ∧
      ‖followerForceVec (followerForceMag E I theta L d) theta‖ * d = E * I * theta / L := by
  have hmul : followerForceMag E I theta L d * d = E * I * theta / L := by
    rw [followerForceMag_def]; field_simp [hd.ne']
  have hnonneg : 0 ≤ E * I * theta / (L * d) :=
    div_nonneg (mul_nonneg (mul_nonneg hE hI) htheta) (mul_pos hL hd).le
  rw [norm_followerForceVec, followerForceMag_def, abs_of_nonneg hnonneg]; exact ⟨hmul, hmul⟩
/-- Root-mean-square nodal displacement norm `U_Norm = √((∑_{P ∈ s} ‖u(P)‖²) / |s|)`. -/
noncomputable def dispVectorNorm {α : Type*} (s : Finset α)
    (u : α → EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt ((∑ p ∈ s, ‖u p‖ ^ 2) / s.card)
theorem dispVectorNorm_def {α : Type*} (s : Finset α) (u : α → EuclideanSpace ℝ (Fin 3)) :
    dispVectorNorm s u = Real.sqrt ((∑ p ∈ s, ‖u p‖ ^ 2) / s.card) := by rfl
/-- Nonnegativity of `dispVectorNorm s u`. -/
theorem dispVectorNorm_nonneg {α : Type*} (s : Finset α) (u : α → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ dispVectorNorm s u := Real.sqrt_nonneg _
/-- Zero-iff characterization of `dispVectorNorm` on a nonempty finite node set `s`. -/
theorem dispVectorNorm_eq_zero_iff {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {u : α → EuclideanSpace ℝ (Fin 3)} : dispVectorNorm s u = 0 ↔ ∀ p ∈ s, u p = 0 := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum_nonneg : 0 ≤ ∑ p ∈ s, ‖u p‖ ^ 2 := Finset.sum_nonneg fun p _ ↦ sq_nonneg ‖u p‖
  rw [dispVectorNorm_def, Real.sqrt_eq_zero (div_nonneg hsum_nonneg hcard_pos.le), div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (Finset.sum_eq_zero fun p hp ↦ by simp [h p hp])⟩
  rcases h with hsum | hcard0
  · rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ sq_nonneg ‖u p‖)] at hsum
    exact fun p hp ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum p hp))
  · exact False.elim (hcard_pos.ne' hcard0)
/-- Homogeneity `dispVectorNorm s (c • u) = |c| * dispVectorNorm s u`. -/
theorem dispVectorNorm_smul {α : Type*} (s : Finset α) (c : ℝ)
    (u : α → EuclideanSpace ℝ (Fin 3)) : dispVectorNorm s (c • u) = |c| * dispVectorNorm s u := by
  have hrew : (∑ p ∈ s, ‖(c • u) p‖ ^ 2) / s.card = c ^ 2 * ((∑ p ∈ s, ‖u p‖ ^ 2) / s.card) := by
    have hterm : ∀ p ∈ s, ‖(c • u) p‖ ^ 2 = c ^ 2 * ‖u p‖ ^ 2 := fun p _ ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_div_assoc]
  rw [dispVectorNorm_def, dispVectorNorm_def, hrew, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]
/-- Triangle inequality for the root-mean-square nodal displacement norm `dispVectorNorm`. -/
theorem dispVectorNorm_add_le {α : Type*} (s : Finset α) (u v : α → EuclideanSpace ℝ (Fin 3)) :
    dispVectorNorm s (u + v) ≤ dispVectorNorm s u + dispVectorNorm s v := by
  have hnorm : ∀ w : α → EuclideanSpace ℝ (Fin 3),
      ‖(WithLp.toLp 2 (fun p : s ↦ w p.1) : PiLp 2 fun _ : s ↦ EuclideanSpace ℝ (Fin 3))‖ =
        Real.sqrt (∑ p ∈ s, ‖w p‖ ^ 2) := fun w ↦ by
    rw [PiLp.norm_eq_of_L2]; congr 1; exact Finset.sum_coe_sort s (fun p ↦ ‖w p‖ ^ 2)
  have htri : Real.sqrt (∑ p ∈ s, ‖(u + v) p‖ ^ 2) ≤
      Real.sqrt (∑ p ∈ s, ‖u p‖ ^ 2) + Real.sqrt (∑ p ∈ s, ‖v p‖ ^ 2) := by
    rw [← hnorm u, ← hnorm v, ← hnorm (u + v)]
    exact norm_add_le (WithLp.toLp 2 fun p : s ↦ u p.1) (WithLp.toLp 2 fun p : s ↦ v p.1)
  have hs : ∀ w : α → EuclideanSpace ℝ (Fin 3),
      dispVectorNorm s w = Real.sqrt (∑ p ∈ s, ‖w p‖ ^ 2) / Real.sqrt s.card :=
    fun w ↦ Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
  rw [hs, hs, hs, ← add_div]; exact div_le_div_of_nonneg_right htri (Real.sqrt_nonneg _)

end Papers.arxiv_2107_13062
