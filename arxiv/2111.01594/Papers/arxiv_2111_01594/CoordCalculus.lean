module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2111_01594.StateSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate Partial Derivatives, Space-Time Commutation, and Multivariable Taylor Remainders

Coordinate partial derivative operators $\partial / \partial x_i$, iterated partial derivatives,
Schwarz symmetry, space-time derivative commutation, multivariable chain rule, and first- and
second-order integral Taylor remainders $R_1$ and $R_2$ on $\mathbb{R}^{n \times |\mathcal{S}|}$
for the mean field and refined mean field accuracy proofs in Section 6.3,
Section 6.4, and Appendix E of Allmeier and Gast
(`arXiv:2111.01594v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01594.coordPartial`, `Papers.arxiv_2111_01594.iteratedCoordPartial`:
  first-order and iterated coordinate partial derivatives along standard basis directions
  `basisVec i.1 i.2`.
* `Papers.arxiv_2111_01594.hasDerivAt_coordPartial_comm`,
  `Papers.arxiv_2111_01594.hasDerivAt_iteratedCoordPartial_comm`: commutation of time derivatives
  $\frac{d}{dt}$ with first and higher spatial partial derivatives.
* `Papers.arxiv_2111_01594.coordPartial_comp`, `Papers.arxiv_2111_01594.coordPartial_comm`:
  multivariable chain rule and Schwarz symmetry of coordinate partial derivatives.
* `Papers.arxiv_2111_01594.taylorRemainder1`, `Papers.arxiv_2111_01594.taylorRemainder2`,
  `Papers.arxiv_2111_01594.sub_eq_sum_coordPartial_add_taylorRemainder1`,
  `Papers.arxiv_2111_01594.sub_eq_sum_coordPartial_add_taylorRemainder2`,
  `Papers.arxiv_2111_01594.abs_taylorRemainder1_le`,
  `Papers.arxiv_2111_01594.abs_taylorRemainder2_le`: integral Taylor remainders and uniform
  Hessian / third-derivative upper bounds.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_01594

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

variable {n : ℕ} {S : Type*}

/-! ### 1. Coordinate Partial Derivatives and Local Congruence -/

/-- Coordinate partial derivative $\frac{\partial g}{\partial x_i}(x)$ of a scalar function
$g : \mathbb{R}^{n \times |\mathcal{S}|} \to \mathbb{R}$ in direction `basisVec i.1 i.2`
(Section 6.1). -/
def coordPartial [DecidableEq S] (i : Fin n × S) (g : (Fin n × S → ℝ) → ℝ)
    (x : Fin n × S → ℝ) : ℝ :=
  fderiv ℝ g x (basisVec i.1 i.2)

/-- Definitional expansion of `coordPartial`. -/
theorem coordPartial_def [DecidableEq S] (i : Fin n × S) (g : (Fin n × S → ℝ) → ℝ)
    (x : Fin n × S → ℝ) :
    coordPartial i g x = fderiv ℝ g x (basisVec i.1 i.2) := rfl

/-- Iterated coordinate partial derivative along a list of coordinate indices
`is : List (Fin n × S)` (Appendix E.1). -/
def iteratedCoordPartial [DecidableEq S] :
    List (Fin n × S) → ((Fin n × S → ℝ) → ℝ) → (Fin n × S → ℝ) → ℝ
  | [], g => g
  | i :: is, g => coordPartial i (iteratedCoordPartial is g)

@[simp, grind =] theorem iteratedCoordPartial_nil [DecidableEq S]
    (g : (Fin n × S → ℝ) → ℝ) :
    iteratedCoordPartial [] g = g := rfl

@[simp, grind =] theorem iteratedCoordPartial_cons [DecidableEq S]
    (i : Fin n × S) (is : List (Fin n × S)) (g : (Fin n × S → ℝ) → ℝ) :
    iteratedCoordPartial (i :: is) g = coordPartial i (iteratedCoordPartial is g) := rfl

/-- Neighborhood congruence for `coordPartial`. -/
theorem coordPartial_congr_nhds [DecidableEq S] {i : Fin n × S}
    {g₁ g₂ : (Fin n × S → ℝ) → ℝ} {x : Fin n × S → ℝ}
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    coordPartial i g₁ =ᶠ[𝓝 x] coordPartial i g₂ := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [coordPartial_def, coordPartial_def, hy]

/-- Pointwise local congruence for `coordPartial` from eventual equality on `𝓝 x`. -/
theorem coordPartial_eq_of_eventuallyEq [DecidableEq S] {i : Fin n × S}
    {g₁ g₂ : (Fin n × S → ℝ) → ℝ} {x : Fin n × S → ℝ}
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    coordPartial i g₁ x = coordPartial i g₂ x :=
  (coordPartial_congr_nhds h).self_of_nhds

/-- Neighborhood congruence for `iteratedCoordPartial`. -/
theorem iteratedCoordPartial_congr_nhds [DecidableEq S] {is : List (Fin n × S)}
    {g₁ g₂ : (Fin n × S → ℝ) → ℝ} {x : Fin n × S → ℝ}
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    iteratedCoordPartial is g₁ =ᶠ[𝓝 x] iteratedCoordPartial is g₂ := by
  induction is with
  | nil => simpa using h
  | cons i is ih => exact coordPartial_congr_nhds ih

/-- Pointwise local congruence for `iteratedCoordPartial` from eventual equality on `𝓝 x`. -/
theorem iteratedCoordPartial_eq_of_eventuallyEq [DecidableEq S]
    {is : List (Fin n × S)} {g₁ g₂ : (Fin n × S → ℝ) → ℝ} {x : Fin n × S → ℝ}
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    iteratedCoordPartial is g₁ x = iteratedCoordPartial is g₂ x :=
  (iteratedCoordPartial_congr_nhds h).self_of_nhds

/-! ### 2. Smoothness and Space-Time Derivative Commutation -/

/-- If `g` is smooth (`C^∞`), then `coordPartial i g` is smooth. -/
theorem ContDiff.coordPartial [Fintype S] [DecidableEq S] {i : Fin n × S}
    {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Papers.arxiv_2111_01594.coordPartial i g) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  exact hf.clm_apply contDiff_const

/-- If `g` is smooth (`C^∞`), then `iteratedCoordPartial is g` is smooth for every list `is`. -/
theorem ContDiff.iteratedCoordPartial [Fintype S] [DecidableEq S] {is : List (Fin n × S)}
    {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Papers.arxiv_2111_01594.iteratedCoordPartial is g) := by
  induction is with
  | nil => exact hg
  | cons i is ih => exact ContDiff.coordPartial ih

/-- Joint space-time smoothness of `(x, t) ↦ coordPartial i (fun y ↦ Φ y t) x`. -/
theorem ContDiff.coordPartial_fst [Fintype S] [DecidableEq S] {i : Fin n × S}
    {Φ : (Fin n × S → ℝ) → ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun p : (Fin n × S → ℝ) × ℝ ↦ Φ p.1 p.2)) :
    ContDiff ℝ ∞
      (fun p : (Fin n × S → ℝ) × ℝ ↦
        Papers.arxiv_2111_01594.coordPartial i (fun y ↦ Φ y p.2) p.1) := by
  have huncurry :
      ContDiff ℝ ∞
        (Function.uncurry fun (p : (Fin n × S → ℝ) × ℝ) (y : Fin n × S → ℝ) ↦ Φ y p.2) :=
    hΦ.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact ContDiff.fderiv_apply (m := ∞) (n := ∞) huncurry contDiff_fst contDiff_const (by simp)

/-- Joint space-time smoothness of `(x, t) ↦ iteratedCoordPartial is (fun y ↦ Φ y t) x`. -/
theorem ContDiff.iteratedCoordPartial_fst [Fintype S] [DecidableEq S] {is : List (Fin n × S)}
    {Φ : (Fin n × S → ℝ) → ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun p : (Fin n × S → ℝ) × ℝ ↦ Φ p.1 p.2)) :
    ContDiff ℝ ∞
      (fun p : (Fin n × S → ℝ) × ℝ ↦
        Papers.arxiv_2111_01594.iteratedCoordPartial is (fun y ↦ Φ y p.2) p.1) := by
  induction is with
  | nil => exact hΦ
  | cons i is ih =>
    exact ContDiff.coordPartial_fst
      (Φ := fun y r ↦ Papers.arxiv_2111_01594.iteratedCoordPartial is (fun z ↦ Φ z r) y) ih

/-- Commutation of $\frac{d}{dt}$ with a spatial partial derivative $\frac{\partial}{\partial x_i}$
for any jointly smooth space-time map `Φ` (Appendix E.1). -/
theorem hasDerivAt_coordPartial_comm [Fintype S] [DecidableEq S] {i : Fin n × S}
    {Φ : (Fin n × S → ℝ) → ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun p : (Fin n × S → ℝ) × ℝ ↦ Φ p.1 p.2))
    (x : Fin n × S → ℝ) (t : ℝ) :
    HasDerivAt (fun r ↦ coordPartial i (fun y ↦ Φ y r) x)
      (coordPartial i (fun y ↦ deriv (Φ y) t) x) t := by
  let F : (Fin n × S → ℝ) × ℝ → ℝ := fun p ↦ Φ p.1 p.2
  let v : (Fin n × S → ℝ) × ℝ := (basisVec i.1 i.2, 0)
  let w : (Fin n × S → ℝ) × ℝ := (0, 1)
  have hF_diff : Differentiable ℝ F := hΦ.differentiable (by simp)
  have hF'_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hΦ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hcoord : ∀ y r, coordPartial i (fun z ↦ Φ z r) y = fderiv ℝ F (y, r) v := by
    intro y r
    have hcomp := HasFDerivAt.comp y (hF_diff (y, r)).hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) y r)
    change fderiv ℝ (F ∘ fun e ↦ (e, r)) y (basisVec i.1 i.2) = fderiv ℝ F (y, r) v
    rw [hcomp.fderiv]
    rfl
  have htime : ∀ y r, deriv (Φ y) r = fderiv ℝ F (y, r) w := by
    intro y r
    have hpath : HasDerivAt (fun s : ℝ ↦ (y, s)) w r :=
      (hasDerivAt_const r y).prodMk (hasDerivAt_id' r)
    exact ((hF_diff (y, r)).hasFDerivAt.comp_hasDerivAt r hpath).deriv
  have hGv : HasFDerivAt (fun p ↦ fderiv ℝ F p v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ F) (x, t))) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (x, t) (hF'_diff (x, t)).hasFDerivAt
  have hGw : HasFDerivAt (fun p ↦ fderiv ℝ F p w)
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ F) (x, t))) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (x, t) (hF'_diff (x, t)).hasFDerivAt
  have hpath_t : HasDerivAt (fun r : ℝ ↦ (x, r)) w t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have h1 : HasDerivAt (fun r ↦ fderiv ℝ F (x, r) v)
      (fderiv ℝ (fderiv ℝ F) (x, t) w v) t :=
    hGv.comp_hasDerivAt t hpath_t
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ F (y, t) w) x (basisVec i.1 i.2) =
      fderiv ℝ (fderiv ℝ F) (x, t) v w := by
    have hcomp := HasFDerivAt.comp x hGw (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    change fderiv ℝ ((fun p ↦ fderiv ℝ F p w) ∘ fun e ↦ (e, t)) x (basisVec i.1 i.2) =
      fderiv ℝ (fderiv ℝ F) (x, t) v w
    rw [hcomp.fderiv]
    rfl
  have hsymm : fderiv ℝ (fderiv ℝ F) (x, t) w v = fderiv ℝ (fderiv ℝ F) (x, t) v w :=
    (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v
  simp_rw [hcoord x, htime _ t]
  rw [coordPartial_def, h2, ← hsymm]
  exact h1

/-- Commutation of $\frac{d}{dt}$ with iterated spatial partial derivatives
`iteratedCoordPartial is` for any jointly smooth space-time map `Φ`
(Appendix E.1). -/
theorem hasDerivAt_iteratedCoordPartial_comm [Fintype S] [DecidableEq S]
    {Φ : (Fin n × S → ℝ) → ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ (fun p : (Fin n × S → ℝ) × ℝ ↦ Φ p.1 p.2))
    (is : List (Fin n × S)) (x : Fin n × S → ℝ) (t : ℝ) :
    HasDerivAt (fun r ↦ iteratedCoordPartial is (fun y ↦ Φ y r) x)
      (iteratedCoordPartial is (fun y ↦ deriv (Φ y) t) x) t := by
  induction is generalizing x with
  | nil =>
    have hsmooth : ContDiff ℝ ∞ (Φ x) :=
      hΦ.comp (contDiff_const.prodMk contDiff_id)
    exact (hsmooth.differentiable (by simp) t).hasDerivAt
  | cons i is ih =>
    let Ψ : (Fin n × S → ℝ) → ℝ → ℝ := fun y r ↦ iteratedCoordPartial is (fun z ↦ Φ z r) y
    have hΨ : ContDiff ℝ ∞ (fun p : (Fin n × S → ℝ) × ℝ ↦ Ψ p.1 p.2) :=
      ContDiff.iteratedCoordPartial_fst hΦ
    have hstep := hasDerivAt_coordPartial_comm (i := i) hΨ x t
    have hderiv_eq : (fun y ↦ deriv (Ψ y) t) =
        iteratedCoordPartial is (fun z ↦ deriv (Φ z) t) := by
      ext y
      exact (ih y).deriv
    rw [iteratedCoordPartial_cons, ← hderiv_eq]
    exact hstep

/-! ### 3. Algebraic Calculus Rules, Basis Expansion, Chain Rule, and Schwarz Symmetry -/

@[simp] theorem coordPartial_const [DecidableEq S] (i : Fin n × S) (c : ℝ)
    (x : Fin n × S → ℝ) :
    coordPartial i (fun _ ↦ c) x = 0 := by
  simp [coordPartial_def]

@[simp] theorem iteratedCoordPartial_zero [DecidableEq S] (is : List (Fin n × S)) :
    iteratedCoordPartial is (fun _ : Fin n × S → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    ext x
    simp [ih]

/-- Coordinate partial derivative of a coordinate projection `y ↦ y p`. -/
theorem coordPartial_eval [DecidableEq S] (i p : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial i (fun y ↦ y p) x = if p = i then 1 else 0 := by
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × S ↦ ℝ) p
  have hproj : HasFDerivAt (fun y : Fin n × S → ℝ ↦ y p) proj x := proj.hasFDerivAt
  rw [coordPartial_def, hproj.fderiv]
  change basisVec i.1 i.2 p = _
  rw [basisVec_apply]

/-- Linearity of `coordPartial` under addition. -/
theorem coordPartial_add [Finite S] [DecidableEq S] (i : Fin n × S)
    {f g : (Fin n × S → ℝ) → ℝ} {x : Fin n × S → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial i (fun y ↦ f y + g y) x = coordPartial i f x + coordPartial i g x := by
  let _ := Fintype.ofFinite S
  rw [coordPartial_def, coordPartial_def, coordPartial_def,
    (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]
  rfl

/-- Linearity of `coordPartial` under subtraction. -/
theorem coordPartial_sub [Finite S] [DecidableEq S] (i : Fin n × S)
    {f g : (Fin n × S → ℝ) → ℝ} {x : Fin n × S → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial i (fun y ↦ f y - g y) x = coordPartial i f x - coordPartial i g x := by
  let _ := Fintype.ofFinite S
  rw [coordPartial_def, coordPartial_def, coordPartial_def,
    (hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]
  rfl

/-- Constant scalar factor rule for `coordPartial` (valid unconditionally via
`fderiv_const_smul_field`). -/
theorem coordPartial_const_mul [Finite S] [DecidableEq S] (i : Fin n × S) (c : ℝ)
    (g : (Fin n × S → ℝ) → ℝ) (x : Fin n × S → ℝ) :
    coordPartial i (fun y ↦ c * g y) x = c * coordPartial i g x := by
  let _ := Fintype.ofFinite S
  have h := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := g) c) x
  change fderiv ℝ (c • g) x (basisVec i.1 i.2) = c * coordPartial i g x
  rw [h]
  simp [coordPartial_def]

/-- Right constant scalar factor rule for `coordPartial`. -/
theorem coordPartial_mul_const [Finite S] [DecidableEq S] (i : Fin n × S)
    (g : (Fin n × S → ℝ) → ℝ) (c : ℝ) (x : Fin n × S → ℝ) :
    coordPartial i (fun y ↦ g y * c) x = coordPartial i g x * c := by
  have h : (fun y ↦ g y * c) = fun y ↦ c * g y := by ext y; ring
  rw [h, coordPartial_const_mul, mul_comm]

/-- Left constant scalar factor rule for `iteratedCoordPartial`. -/
theorem iteratedCoordPartial_const_mul [Finite S] [DecidableEq S] (is : List (Fin n × S))
    (c : ℝ) (g : (Fin n × S → ℝ) → ℝ) (x : Fin n × S → ℝ) :
    iteratedCoordPartial is (fun y ↦ c * g y) x = c * iteratedCoordPartial is g x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    have hfun : iteratedCoordPartial is (fun y ↦ c * g y) =
        fun y ↦ c * iteratedCoordPartial is g y := funext ih
    rw [iteratedCoordPartial_cons, hfun, coordPartial_const_mul, iteratedCoordPartial_cons]

/-- Right constant scalar factor rule for `iteratedCoordPartial`. -/
theorem iteratedCoordPartial_mul_const [Finite S] [DecidableEq S] (is : List (Fin n × S))
    (g : (Fin n × S → ℝ) → ℝ) (c : ℝ) (x : Fin n × S → ℝ) :
    iteratedCoordPartial is (fun y ↦ g y * c) x = iteratedCoordPartial is g x * c := by
  have h : (fun y ↦ g y * c) = fun y ↦ c * g y := by ext y; ring
  rw [h, iteratedCoordPartial_const_mul, mul_comm]

/-- Leibniz product rule for `coordPartial`. -/
theorem coordPartial_mul [Finite S] [DecidableEq S] (i : Fin n × S)
    {f g : (Fin n × S → ℝ) → ℝ} {x : Fin n × S → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial i (fun y ↦ f y * g y) x =
      coordPartial i f x * g x + f x * coordPartial i g x := by
  let _ := Fintype.ofFinite S
  rw [coordPartial_def, coordPartial_def, coordPartial_def,
    (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Finite-sum linearity of `coordPartial`. -/
theorem coordPartial_sum [Finite S] [DecidableEq S] {ι : Type*} (i : Fin n × S) (s : Finset ι)
    {f : ι → (Fin n × S → ℝ) → ℝ} {x : Fin n × S → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    coordPartial i (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, coordPartial i (f a) x := by
  let _ := Fintype.ofFinite S
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hdiff_s : DifferentiableAt ℝ (fun y ↦ ∑ b ∈ s, f b y) x :=
      DifferentiableAt.fun_sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [coordPartial_add i (hf a (Finset.mem_insert_self a s)) hdiff_s,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

/-- Finite-sum linearity of `iteratedCoordPartial` for smooth summands. -/
theorem iteratedCoordPartial_sum [Fintype S] [DecidableEq S] {ι : Type*} (is : List (Fin n × S))
    (s : Finset ι) {f : ι → (Fin n × S → ℝ) → ℝ}
    (hf : ∀ a ∈ s, ContDiff ℝ ∞ (f a)) (x : Fin n × S → ℝ) :
    iteratedCoordPartial is (fun y ↦ ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, iteratedCoordPartial is (f a) x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
    have hfun : iteratedCoordPartial is (fun y ↦ ∑ a ∈ s, f a y) =
        fun y ↦ ∑ a ∈ s, iteratedCoordPartial is (f a) y := funext ih
    rw [iteratedCoordPartial_cons, hfun, coordPartial_sum i s]
    · rfl
    · intro a ha
      exact (ContDiff.iteratedCoordPartial (hf a ha)).differentiable (by simp) x

/-- Standard basis expansion $v = \sum_{i \in \mathcal{I}} v_i \mathbf{e}_i$ in
$\mathbb{R}^{n \times |\mathcal{S}|}$. -/
theorem eq_sum_apply_smul_basisVec [Fintype S] [DecidableEq S] (v : Fin n × S → ℝ) :
    v = ∑ i : Fin n × S, v i • basisVec i.1 i.2 := by
  ext p
  simp [Finset.sum_apply, basisVec_apply]

/-- Directional Fréchet derivative expansion
$D g(x)(v) = \sum_{i \in \mathcal{I}} \frac{\partial g}{\partial x_i}(x) v_i$. -/
theorem fderiv_apply_eq_sum_coordPartial [Fintype S] [DecidableEq S]
    (g : (Fin n × S → ℝ) → ℝ) (x v : Fin n × S → ℝ) :
    fderiv ℝ g x v = ∑ i : Fin n × S, coordPartial i g x * v i := by
  conv_lhs => rw [eq_sum_apply_smul_basisVec v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordPartial_def, mul_comm]

/-- Multivariable chain rule
$\frac{\partial (h \circ \Phi)}{\partial x_i}(x) =
\sum_{u \in \mathcal{I}} \frac{\partial h}{\partial x_u}(\Phi(x))
\frac{\partial \Phi_u}{\partial x_i}(x)$ (Appendix E.1 & E.4). -/
theorem coordPartial_comp [Fintype S] [DecidableEq S] (i : Fin n × S)
    {h : (Fin n × S → ℝ) → ℝ} {Φ : (Fin n × S → ℝ) → (Fin n × S → ℝ)}
    {x : Fin n × S → ℝ}
    (hh : DifferentiableAt ℝ h (Φ x))
    (hΦ : ∀ u, DifferentiableAt ℝ (fun y ↦ Φ y u) x) :
    coordPartial i (fun y ↦ h (Φ y)) x =
      ∑ u : Fin n × S, coordPartial u h (Φ x) * coordPartial i (fun y ↦ Φ y u) x := by
  have hΦ_diff : DifferentiableAt ℝ Φ x := differentiableAt_pi.mpr hΦ
  have hcomp : HasFDerivAt (fun y ↦ h (Φ y)) ((fderiv ℝ h (Φ x)).comp (fderiv ℝ Φ x)) x :=
    hh.hasFDerivAt.comp x hΦ_diff.hasFDerivAt
  rw [coordPartial_def, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_sum_coordPartial]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × S ↦ ℝ) u
  have hu : HasFDerivAt (fun y ↦ Φ y u) (proj.comp (fderiv ℝ Φ x)) x :=
    proj.hasFDerivAt.comp x hΦ_diff.hasFDerivAt
  rw [coordPartial_def u, coordPartial_def i, hu.fderiv]
  rfl

/-- Schwarz symmetry $\frac{\partial^2 g}{\partial x_i \partial x_j}(x) =
\frac{\partial^2 g}{\partial x_j \partial x_i}(x)$ for smooth functions $g$. -/
theorem coordPartial_comm [Fintype S] [DecidableEq S] {g : (Fin n × S → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (i j : Fin n × S) (x : Fin n × S → ℝ) :
    coordPartial i (coordPartial j g) x = coordPartial j (coordPartial i g) x := by
  have hf : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hj : HasFDerivAt (coordPartial j g)
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec j.1 j.2)).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec j.1 j.2)).hasFDerivAt.comp x hf.hasFDerivAt
  have hi : HasFDerivAt (coordPartial i g)
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec i.1 i.2)).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec i.1 i.2)).hasFDerivAt.comp x hf.hasFDerivAt
  rw [coordPartial_def i, hj.fderiv, coordPartial_def j, hi.fderiv]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (basisVec i.1 i.2) (basisVec j.1 j.2)

/-! ### 4. Multivariable Integral Taylor Remainders $R_1$ and $R_2$ -/

/-- First-order multivariable Taylor integral remainder
$R_1(x, x') = \int_0^1 (1 - \nu) \sum_{i, j}
\frac{\partial^2 g}{\partial x_i \partial x_j}(x + \nu(x' - x))(x'_i - x_i)(x'_j - x_j)\, d\nu$
(Section 6.3 `\label{eq:expansion2}` & Appendix E.2 `\label{lemma:taylor_remainder}`). -/
def taylorRemainder1 [Fintype S] [DecidableEq S]
    (g : (Fin n × S → ℝ) → ℝ) (x x' : Fin n × S → ℝ) : ℝ :=
  ∫ ν in (0 : ℝ)..1, (1 - ν) *
    ∑ i : Fin n × S, ∑ j : Fin n × S,
      coordPartial i (coordPartial j g) (x + ν • (x' - x)) * (x' i - x i) * (x' j - x j)

/-- Definitional expansion of `taylorRemainder1`. -/
theorem taylorRemainder1_def [Fintype S] [DecidableEq S]
    (g : (Fin n × S → ℝ) → ℝ) (x x' : Fin n × S → ℝ) :
    taylorRemainder1 g x x' =
      ∫ ν in (0 : ℝ)..1, (1 - ν) *
        ∑ i : Fin n × S, ∑ j : Fin n × S,
          coordPartial i (coordPartial j g) (x + ν • (x' - x)) * (x' i - x i) * (x' j - x j) :=
  rfl

/-- Second-order multivariable Taylor integral remainder
$R_2(x, x') = \frac{1}{2} \int_0^1 (1 - \nu)^2 \sum_{i, j, u}
\frac{\partial^3 g}{\partial x_i \partial x_j \partial x_u}(x + \nu(x' - x))
(x'_i - x_i)(x'_j - x_j)(x'_u - x_u)\, d\nu$
(Section 6.4 `\label{eq:expansion3}` & Appendix E.2 `\label{lemma:taylor_remainder}`). -/
def taylorRemainder2 [Fintype S] [DecidableEq S]
    (g : (Fin n × S → ℝ) → ℝ) (x x' : Fin n × S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ν in (0 : ℝ)..1, (1 - ν) ^ 2 *
    ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
      coordPartial i (coordPartial j (coordPartial u g)) (x + ν • (x' - x)) *
        (x' i - x i) * (x' j - x j) * (x' u - x u)

/-- Definitional expansion of `taylorRemainder2`. -/
theorem taylorRemainder2_def [Fintype S] [DecidableEq S]
    (g : (Fin n × S → ℝ) → ℝ) (x x' : Fin n × S → ℝ) :
    taylorRemainder2 g x x' =
      (1 / 2 : ℝ) * ∫ ν in (0 : ℝ)..1, (1 - ν) ^ 2 *
        ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
          coordPartial i (coordPartial j (coordPartial u g)) (x + ν • (x' - x)) *
            (x' i - x i) * (x' j - x j) * (x' u - x u) :=
  rfl

private theorem hasDerivAt_one_sub (ν : ℝ) : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) ν := by
  have h := (hasDerivAt_const ν (1 : ℝ)).fun_sub (hasDerivAt_id' ν)
  rwa [zero_sub] at h

private theorem hasDerivAt_comp_segment [Fintype S] [DecidableEq S]
    {h : (Fin n × S → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h) (x x' : Fin n × S → ℝ) (ν : ℝ) :
    HasDerivAt (fun r : ℝ ↦ h (x + r • (x' - x)))
      (∑ i : Fin n × S, coordPartial i h (x + ν • (x' - x)) * (x' i - x i)) ν := by
  have hseg : HasDerivAt (fun r : ℝ ↦ x + r • (x' - x)) (x' - x) ν := by
    have hsmul := (hasDerivAt_id' ν).smul_const (x' - x)
    rw [one_smul] at hsmul
    exact hsmul.const_add x
  have hcomp : HasDerivAt (fun r : ℝ ↦ h (x + r • (x' - x)))
      (fderiv ℝ h (x + ν • (x' - x)) (x' - x)) ν :=
    (hh.differentiable (by simp) (x + ν • (x' - x))).hasFDerivAt.comp_hasDerivAt ν hseg
  rwa [fderiv_apply_eq_sum_coordPartial] at hcomp

/-- Exact first-order Taylor expansion with integral remainder `taylorRemainder1`
(Section 6.3). -/
theorem sub_eq_sum_coordPartial_add_taylorRemainder1 [Fintype S] [DecidableEq S]
    {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (x x' : Fin n × S → ℝ) :
    g x' - g x =
      (∑ i : Fin n × S, coordPartial i g x * (x' i - x i)) + taylorRemainder1 g x x' := by
  let φ₀ : ℝ → ℝ := fun ν ↦ g (x + ν • (x' - x))
  let φ₁ : ℝ → ℝ := fun ν ↦ ∑ j : Fin n × S, coordPartial j g (x + ν • (x' - x)) * (x' j - x j)
  let φ₂ : ℝ → ℝ := fun ν ↦ ∑ i : Fin n × S, ∑ j : Fin n × S,
    coordPartial i (coordPartial j g) (x + ν • (x' - x)) * (x' i - x i) * (x' j - x j)
  let ψ : ℝ → ℝ := fun ν ↦ φ₀ ν + (1 - ν) * φ₁ ν
  have hφ₀ : ∀ ν, HasDerivAt φ₀ (φ₁ ν) ν := hasDerivAt_comp_segment hg x x'
  have hφ₁ : ∀ ν, HasDerivAt φ₁ (φ₂ ν) ν := by
    intro ν
    have hsum : HasDerivAt φ₁
        (∑ j : Fin n × S,
          (∑ i : Fin n × S,
            coordPartial i (coordPartial j g) (x + ν • (x' - x)) * (x' i - x i)) *
            (x' j - x j)) ν :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_comp_segment (ContDiff.coordPartial (i := j) hg) x x' ν).mul_const (x' j - x j)
    have heq : (∑ j : Fin n × S,
          (∑ i : Fin n × S,
            coordPartial i (coordPartial j g) (x + ν • (x' - x)) * (x' i - x i)) *
            (x' j - x j)) = φ₂ ν := by
      simp only [φ₂, Finset.sum_mul]
      exact Finset.sum_comm
    rwa [heq] at hsum
  have hψ : ∀ ν ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ ((1 - ν) * φ₂ ν) ν := by
    intro ν _
    have h := (hφ₀ ν).fun_add ((hasDerivAt_one_sub ν).fun_mul (hφ₁ ν))
    have hval : φ₁ ν + (-1 * φ₁ ν + (1 - ν) * φ₂ ν) = (1 - ν) * φ₂ ν := by ring
    rwa [hval] at h
  have hφ₂_cont : Continuous φ₂ := by
    have hsm : ∀ i j : Fin n × S, Continuous (coordPartial i (coordPartial j g)) := fun i j ↦
      (ContDiff.coordPartial (ContDiff.coordPartial hg)).continuous
    dsimp [φ₂]
    fun_prop
  have hcont : Continuous (fun ν : ℝ ↦ (1 - ν) * φ₂ ν) :=
    (continuous_const.sub continuous_id).mul hφ₂_cont
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ (hcont.intervalIntegrable 0 1)
  rw [taylorRemainder1_def]
  change g x' - g x = (∑ i, coordPartial i g x * (x' i - x i)) + ∫ ν in (0 : ℝ)..1, (1 - ν) * φ₂ ν
  rw [hint]
  simp only [ψ, φ₀, φ₁]
  have hx1 : x + (1 : ℝ) • (x' - x) = x' := by simp
  have hx0 : x + (0 : ℝ) • (x' - x) = x := by simp
  rw [hx1, hx0]
  ring

/-- Exact second-order Taylor expansion with integral remainder `taylorRemainder2`
(Section 6.4). -/
theorem sub_eq_sum_coordPartial_add_taylorRemainder2 [Fintype S] [DecidableEq S]
    {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (x x' : Fin n × S → ℝ) :
    g x' - g x =
      (∑ i : Fin n × S, coordPartial i g x * (x' i - x i)) +
      (1 / 2 : ℝ) * (∑ i : Fin n × S, ∑ j : Fin n × S,
        coordPartial i (coordPartial j g) x * (x' i - x i) * (x' j - x j)) +
      taylorRemainder2 g x x' := by
  let φ₀ : ℝ → ℝ := fun ν ↦ g (x + ν • (x' - x))
  let φ₁ : ℝ → ℝ := fun ν ↦ ∑ u : Fin n × S, coordPartial u g (x + ν • (x' - x)) * (x' u - x u)
  let φ₂ : ℝ → ℝ := fun ν ↦ ∑ j : Fin n × S, ∑ u : Fin n × S,
    coordPartial j (coordPartial u g) (x + ν • (x' - x)) * (x' j - x j) * (x' u - x u)
  let φ₃ : ℝ → ℝ := fun ν ↦ ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
    coordPartial i (coordPartial j (coordPartial u g)) (x + ν • (x' - x)) *
      (x' i - x i) * (x' j - x j) * (x' u - x u)
  let ψ : ℝ → ℝ := fun ν ↦ φ₀ ν + (1 - ν) * φ₁ ν + (1 / 2 : ℝ) * (1 - ν) ^ 2 * φ₂ ν
  have hφ₀ : ∀ ν, HasDerivAt φ₀ (φ₁ ν) ν := hasDerivAt_comp_segment hg x x'
  have hφ₁ : ∀ ν, HasDerivAt φ₁ (φ₂ ν) ν := by
    intro ν
    have hsum := HasDerivAt.fun_sum fun u (_ : u ∈ Finset.univ) ↦
      (hasDerivAt_comp_segment (ContDiff.coordPartial (i := u) hg) x x' ν).mul_const (x' u - x u)
    have heq : (∑ u : Fin n × S,
          (∑ j : Fin n × S,
            coordPartial j (coordPartial u g) (x + ν • (x' - x)) * (x' j - x j)) *
            (x' u - x u)) = φ₂ ν := by
      simp only [φ₂, Finset.sum_mul]
      exact Finset.sum_comm
    rwa [heq] at hsum
  have hφ₂ : ∀ ν, HasDerivAt φ₂ (φ₃ ν) ν := by
    intro ν
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun u (_ : u ∈ Finset.univ) ↦
        ((hasDerivAt_comp_segment
          (ContDiff.coordPartial (i := j) (ContDiff.coordPartial (i := u) hg)) x x' ν).mul_const
          (x' j - x j)).mul_const (x' u - x u)
    have heq : (∑ j : Fin n × S, ∑ u : Fin n × S,
          (∑ i : Fin n × S,
            coordPartial i (coordPartial j (coordPartial u g)) (x + ν • (x' - x)) *
              (x' i - x i)) * (x' j - x j) * (x' u - x u)) = φ₃ ν := by
      simp only [φ₃, Finset.sum_mul]
      exact (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rwa [heq] at hsum
  have hψ : ∀ ν ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ ((1 / 2 : ℝ) * ((1 - ν) ^ 2 * φ₃ ν)) ν := by
    intro ν _
    have hquad : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (1 - r) ^ 2) (-(1 - ν)) ν := by
      have hp := ((hasDerivAt_one_sub ν).fun_pow 2).const_mul (1 / 2 : ℝ)
      have hv : (1 / 2 : ℝ) * ((2 : ℕ) * (1 - ν) ^ (2 - 1) * (-1)) = -(1 - ν) := by
        push_cast; ring
      rwa [hv] at hp
    have h := ((hφ₀ ν).fun_add ((hasDerivAt_one_sub ν).fun_mul (hφ₁ ν))).fun_add
      (hquad.fun_mul (hφ₂ ν))
    have hval : φ₁ ν + (-1 * φ₁ ν + (1 - ν) * φ₂ ν) +
        (-(1 - ν) * φ₂ ν + (1 / 2 : ℝ) * (1 - ν) ^ 2 * φ₃ ν) =
        (1 / 2 : ℝ) * ((1 - ν) ^ 2 * φ₃ ν) := by ring
    rwa [hval] at h
  have hφ₃_cont : Continuous φ₃ := by
    have hsm : ∀ i j u : Fin n × S,
        Continuous (coordPartial i (coordPartial j (coordPartial u g))) := fun i j u ↦
      (ContDiff.coordPartial (ContDiff.coordPartial (ContDiff.coordPartial hg))).continuous
    dsimp [φ₃]
    fun_prop
  have hcont : Continuous (fun ν : ℝ ↦ (1 - ν) ^ 2 * φ₃ ν) :=
    ((continuous_const.sub continuous_id).pow 2).mul hφ₃_cont
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ
    ((continuous_const.mul hcont).intervalIntegrable 0 1)
  have hrem : taylorRemainder2 g x x' = ψ 1 - ψ 0 := by
    rw [taylorRemainder2_def]
    change (1 / 2 : ℝ) * ∫ ν in (0 : ℝ)..1, (1 - ν) ^ 2 * φ₃ ν = ψ 1 - ψ 0
    rw [← intervalIntegral.integral_const_mul, hint]
  rw [hrem]
  simp only [ψ, φ₀, φ₁, φ₂]
  have hx1 : x + (1 : ℝ) • (x' - x) = x' := by simp
  have hx0 : x + (0 : ℝ) • (x' - x) = x := by simp
  rw [hx1, hx0]
  ring

/-- Upper bound on `|taylorRemainder1 g x x'|` from entrywise second-derivative bounds along the
segment $[x, x']$ (Appendix E.2). -/
theorem abs_taylorRemainder1_le [Fintype S] [DecidableEq S]
    {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {x x' : Fin n × S → ℝ}
    {B : (Fin n × S) → (Fin n × S) → ℝ}
    (hB : ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      |coordPartial i (coordPartial j g) (x + ν • (x' - x))| ≤ B i j) :
    |taylorRemainder1 g x x'| ≤
      (1 / 2 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S,
        B i j * |x' i - x i| * |x' j - x j| := by
  let C : ℝ := ∑ i : Fin n × S, ∑ j : Fin n × S, B i j * |x' i - x i| * |x' j - x j|
  let f : ℝ → ℝ := fun ν ↦ (1 - ν) * ∑ i : Fin n × S, ∑ j : Fin n × S,
    coordPartial i (coordPartial j g) (x + ν • (x' - x)) * (x' i - x i) * (x' j - x j)
  have hf_cont : Continuous f := by
    have hsm : ∀ i j : Fin n × S, Continuous (coordPartial i (coordPartial j g)) := fun i j ↦
      (ContDiff.coordPartial (ContDiff.coordPartial hg)).continuous
    dsimp [f]
    fun_prop
  have hpoint : ∀ ν ∈ Set.Icc (0 : ℝ) 1, |f ν| ≤ (1 - ν) * C := by
    intro ν hν
    have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν.2
    rw [abs_mul, abs_of_nonneg h1ν]
    refine mul_le_mul_of_nonneg_left ?_ h1ν
    calc |∑ i : Fin n × S, ∑ j : Fin n × S,
            coordPartial i (coordPartial j g) (x + ν • (x' - x)) * (x' i - x i) * (x' j - x j)|
        ≤ ∑ i : Fin n × S, ∑ j : Fin n × S,
            |coordPartial i (coordPartial j g) (x + ν • (x' - x)) * (x' i - x i) * (x' j - x j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ C := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hB ν hν i j) (abs_nonneg _)) (abs_nonneg _)
  have hint_val : (∫ ν in (0 : ℝ)..1, (1 - ν) * C) = (1 / 2 : ℝ) * C := by
    have hd : ∀ ν ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -(1 / 2 : ℝ) * (1 - r) ^ 2 * C) ((1 - ν) * C) ν := by
      intro ν _
      have hp := (((hasDerivAt_one_sub ν).fun_pow 2).const_mul (-(1 / 2 : ℝ))).mul_const C
      have hv : -(1 / 2 : ℝ) * ((2 : ℕ) * (1 - ν) ^ (2 - 1) * (-1)) * C = (1 - ν) * C := by
        push_cast; ring
      rwa [hv] at hp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)]
    ring
  rw [taylorRemainder1_def]
  calc |∫ ν in (0 : ℝ)..1, f ν|
      ≤ ∫ ν in (0 : ℝ)..1, |f ν| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ ν in (0 : ℝ)..1, (1 - ν) * C :=
        intervalIntegral.integral_mono_on zero_le_one
          (hf_cont.abs.intervalIntegrable 0 1)
          (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
          hpoint
    _ = (1 / 2 : ℝ) * C := hint_val

/-- Upper bound on `|taylorRemainder2 g x x'|` from entrywise third-derivative bounds along the
segment $[x, x']$ (Appendix E.2). -/
theorem abs_taylorRemainder2_le [Fintype S] [DecidableEq S]
    {g : (Fin n × S → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) {x x' : Fin n × S → ℝ}
    {B : (Fin n × S) → (Fin n × S) → (Fin n × S) → ℝ}
    (hB : ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∀ i j u,
      |coordPartial i (coordPartial j (coordPartial u g)) (x + ν • (x' - x))| ≤ B i j u) :
    |taylorRemainder2 g x x'| ≤
      (1 / 6 : ℝ) * ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
        B i j u * |x' i - x i| * |x' j - x j| * |x' u - x u| := by
  let C : ℝ := ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
    B i j u * |x' i - x i| * |x' j - x j| * |x' u - x u|
  let f : ℝ → ℝ := fun ν ↦ (1 - ν) ^ 2 * ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
    coordPartial i (coordPartial j (coordPartial u g)) (x + ν • (x' - x)) *
      (x' i - x i) * (x' j - x j) * (x' u - x u)
  have hf_cont : Continuous f := by
    have hsm : ∀ i j u : Fin n × S,
        Continuous (coordPartial i (coordPartial j (coordPartial u g))) := fun i j u ↦
      (ContDiff.coordPartial (ContDiff.coordPartial (ContDiff.coordPartial hg))).continuous
    dsimp [f]
    fun_prop
  have hpoint : ∀ ν ∈ Set.Icc (0 : ℝ) 1, |f ν| ≤ (1 - ν) ^ 2 * C := by
    intro ν hν
    have hsq : 0 ≤ (1 - ν) ^ 2 := sq_nonneg (1 - ν)
    rw [abs_mul, abs_of_nonneg hsq]
    refine mul_le_mul_of_nonneg_left ?_ hsq
    calc |∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
            coordPartial i (coordPartial j (coordPartial u g)) (x + ν • (x' - x)) *
              (x' i - x i) * (x' j - x j) * (x' u - x u)|
        ≤ ∑ i : Fin n × S, ∑ j : Fin n × S, ∑ u : Fin n × S,
            |coordPartial i (coordPartial j (coordPartial u g)) (x + ν • (x' - x)) *
              (x' i - x i) * (x' j - x j) * (x' u - x u)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _))
      _ ≤ C := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun u _ ↦ ?_
          rw [abs_mul, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hB ν hν i j u) (abs_nonneg _))
              (abs_nonneg _))
            (abs_nonneg _)
  have hint_val : (∫ ν in (0 : ℝ)..1, (1 - ν) ^ 2 * C) = (1 / 3 : ℝ) * C := by
    have hd : ∀ ν ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ -(1 / 3 : ℝ) * (1 - r) ^ 3 * C) ((1 - ν) ^ 2 * C) ν := by
      intro ν _
      have hp := (((hasDerivAt_one_sub ν).fun_pow 3).const_mul (-(1 / 3 : ℝ))).mul_const C
      have hv : -(1 / 3 : ℝ) * ((3 : ℕ) * (1 - ν) ^ (3 - 1) * (-1)) * C = (1 - ν) ^ 2 * C := by
        push_cast; ring
      rwa [hv] at hp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((((continuous_const.sub continuous_id).pow 2).mul continuous_const).intervalIntegrable 0 1)]
    ring
  rw [taylorRemainder2_def]
  change |(1 / 2 : ℝ) * ∫ ν in (0 : ℝ)..1, f ν| ≤ (1 / 6 : ℝ) * C
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |∫ ν in (0 : ℝ)..1, f ν|
      ≤ (1 / 2 : ℝ) * ∫ ν in (0 : ℝ)..1, |f ν| :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.abs_integral_le_integral_abs zero_le_one) (by positivity)
    _ ≤ (1 / 2 : ℝ) * ∫ ν in (0 : ℝ)..1, (1 - ν) ^ 2 * C :=
        mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_on zero_le_one
            (hf_cont.abs.intervalIntegrable 0 1)
            ((((continuous_const.sub continuous_id).pow 2).mul
              continuous_const).intervalIntegrable 0 1)
            hpoint)
          (by positivity)
    _ = (1 / 6 : ℝ) * C := by rw [hint_val]; ring

end Papers.arxiv_2111_01594
