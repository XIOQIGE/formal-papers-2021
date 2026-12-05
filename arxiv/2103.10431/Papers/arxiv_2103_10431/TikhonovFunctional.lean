module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Klibanov, V. A. Khoa, A. V. Smirnov,
   L. H. Nguyen, G. W. Bidney, L. H. Nguyen, A. J. Sullivan, V. N. Astratov, "Convexification
   inversion method for nonlinear SAR imaging with experimentally collected data",
   arXiv:2103.10431 (v1), https://arxiv.org/abs/2103.10431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Papers.arxiv_2103_10431.RectangleTraces

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weighted Tikhonov Functional, Fréchet Derivative, and Lipschitz Gradient on `H⁴(R)`

This module formalizes the nonlocal nonlinear hyperbolic differential operator `𝒮(V)`, its
linearization and quadratic remainder, the `L²(0, b)` potential recovery map `p(y) = 4 V_y(y, 0)`,
the Carleman-weighted Tikhonov cost functional `J_{λ, γ}` on `H⁴(R)`, its Fréchet derivative and
`H₀⁴(R)` Riesz gradient, the exact Bregman expansion, and the Lipschitz continuity of `J'_{λ, γ}`
on `\overline{B(M, q₀, q₁)}` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_10431.bottomClosurePt`, `Papers.arxiv_2103_10431.nonlinearDiffOpOnClosure`,
  `Papers.arxiv_2103_10431.nonlinearDiffOp`, `Papers.arxiv_2103_10431.linearizedDiffOp`,
  `Papers.arxiv_2103_10431.quadRemainderOp`, `Papers.arxiv_2103_10431.nonlinearDiffOp_add`,
  `Papers.arxiv_2103_10431.nonlinearDiffOp_ofRectContDiffOn`: nonlocal nonlinear PDE operator
  `𝒮(V) = V_{yy} - 2 V_{yt} + 4 V_y(y, 0) V` on `H⁴(R)`, second-order expansion, `C²(\bar R)`
  bounds, and classical `C⁴(\bar R)` compatibility.
* `Papers.arxiv_2103_10431.recoveredPotential`, `Papers.arxiv_2103_10431.restrictEdgeLpCLM`,
  `Papers.arxiv_2103_10431.recoveredPotential_ae_eq`,
  `Papers.arxiv_2103_10431.norm_restrictEdgeLpCLM_recoveredPotential_le_traceBottomH1`:
  coefficient recovery map `p(y) = 4 V_y(y, 0)` in `L²(0, b)` and sub-interval `L²(0, c)` bounds.
* `Papers.arxiv_2103_10431.tikhonovCost`, `Papers.arxiv_2103_10431.tikhonovFDeriv`,
  `Papers.arxiv_2103_10431.hasFDerivAt_tikhonovCost`, `Papers.arxiv_2103_10431.tikhonovGrad`,
  `Papers.arxiv_2103_10431.tikhonovCost_bregman_eq`: Carleman-weighted Tikhonov functional,
  Fréchet differentiability on `H⁴(R)`, `H₀⁴(R)` Riesz gradient, and exact Bregman identity.
* `Papers.arxiv_2103_10431.tikhonovGradLipConst`,
  `Papers.arxiv_2103_10431.norm_tikhonovGrad_sub_le`,
  `Papers.arxiv_2103_10431.tikhonovGrad_lipschitzOn_admClosedBall`: Lipschitz continuity of
  `J'_{λ, γ}` on `\overline{B(M, q₀, q₁)}`.

## Source correspondence

* `ex_article.tex` (`arXiv:2103.10431v1`), Section 4.1
  (`\eqref{pp2}`) and Section 4.2 (`\eqref{SS}`, `\eqref{JJ}`, Theorem 4.2 ``
  Fréchet derivative claim, noiseless identity lines 913–917, and Theorem 4.5 ``,
  lines 831–852, 913–917, 996–1014). Following Remark 7 (``, lines 820–829) and
  Theorems 4.2–4.5, `tikhonovCost` is defined on `H⁴(R)`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_10431

open Asymptotics Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

local notation "Plane2" => WithLp 2 (ℝ × ℝ)
local notation "rectH(" b ", " T ", " k ")" => WkpHilbert (rectOpens b T) k
local notation "rectCl(" b ", " T ")" => closure (rectOpens b T : Set Plane2)
local notation "edgeLp(" c ")" => Lp ℝ 2 (volume.restrict (Ioo 0 c))

/-- Classical decidability of membership in `closure (rectOpens b Ttilde)`. -/
scoped instance instDecidableMemRectCl (b Ttilde : ℝ) (x : Plane2) :
    Decidable (x ∈ rectCl(b, Ttilde)) := Classical.propDecidable _

/-! ### Nonlocal nonlinear differential operator, linearization, and quadratic remainder -/

/-- Projection of `z = (y, t) ∈ closure R` onto the bottom boundary point `(y, 0) ∈ closure R`. -/
def bottomClosurePt {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (z : rectCl(b, Ttilde)) : rectCl(b, Ttilde) :=
  ⟨planePt (WithLp.ofLp z.1).1 0, planePt_mem_closure_rectOpens hb hT
    (((Set.ext_iff.1 (closure_rectOpens_eq hb hT) z.1).1 z.2).1) ⟨le_rfl, hT.le⟩⟩

@[simp] theorem coe_bottomClosurePt {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (z : rectCl(b, Ttilde)) :
    (bottomClosurePt hb hT z : Plane2) = planePt (WithLp.ofLp z.1).1 0 := by rfl

/-- Continuity of `bottomClosurePt` on `closure R`. -/
theorem continuous_bottomClosurePt {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    Continuous (bottomClosurePt hb hT) :=
  ((contDiff_planePt_left 0).continuous.comp (continuous_fst.comp
    ((WithLp.prod_continuous_ofLp 2 ℝ ℝ).comp continuous_subtype_val))).subtype_mk _

/-- Nonlocal nonlinear operator `𝒮(V)(z) = V_{yy}(z) - 2 V_{yt}(z) + 4 V_y(y, 0) V(z)` on
`closure R`. -/
def nonlinearDiffOpOnClosure {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) (z : rectCl(b, Ttilde)) : ℝ :=
  h4EvalYYCLM hb hT V z - 2 * h4EvalYTCLM hb hT V z +
    4 * h4EvalYCLM hb hT V (bottomClosurePt hb hT z) * h4EvalCLM hb hT V z

/-- Unfolded formula for `nonlinearDiffOpOnClosure`. -/
theorem nonlinearDiffOpOnClosure_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) (z : rectCl(b, Ttilde)) :
    nonlinearDiffOpOnClosure hb hT V z = h4EvalYYCLM hb hT V z - 2 * h4EvalYTCLM hb hT V z +
      4 * h4EvalYCLM hb hT V (bottomClosurePt hb hT z) * h4EvalCLM hb hT V z := by rfl

/-- Nonlocal nonlinear differential operator `𝒮(V)` extended by `0` outside `closure R`. -/
def nonlinearDiffOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) (x : Plane2) : ℝ :=
  if hx : x ∈ rectCl(b, Ttilde) then nonlinearDiffOpOnClosure hb hT V ⟨x, hx⟩ else 0

/-- Unfolded formula for `nonlinearDiffOp`. -/
theorem nonlinearDiffOp_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) (x : Plane2) : nonlinearDiffOp hb hT V x =
      if hx : x ∈ rectCl(b, Ttilde) then nonlinearDiffOpOnClosure hb hT V ⟨x, hx⟩ else 0 := by rfl

/-- Evaluation of `nonlinearDiffOp` at `x ∈ closure R`. -/
theorem nonlinearDiffOp_of_mem {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) {x : Plane2} (hx : x ∈ rectCl(b, Ttilde)) :
    nonlinearDiffOp hb hT V x = nonlinearDiffOpOnClosure hb hT V ⟨x, hx⟩ := by
  simp only [nonlinearDiffOp_def, hx, ↓reduceDIte]

/-- Linearization `L_V(h)(z) = h_{yy}(z) - 2 h_{yt}(z) + 4 V_y(y, 0) h(z) + 4 h_y(y, 0) V(z)` on
`closure R`. -/
def linearizedDiffOpOnClosure {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) (z : rectCl(b, Ttilde)) : ℝ :=
  h4EvalYYCLM hb hT h z - 2 * h4EvalYTCLM hb hT h z +
    4 * h4EvalYCLM hb hT V (bottomClosurePt hb hT z) * h4EvalCLM hb hT h z +
    4 * h4EvalYCLM hb hT h (bottomClosurePt hb hT z) * h4EvalCLM hb hT V z

/-- Unfolded formula for `linearizedDiffOpOnClosure`. -/
theorem linearizedDiffOpOnClosure_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) (z : rectCl(b, Ttilde)) :
    linearizedDiffOpOnClosure hb hT V h z = h4EvalYYCLM hb hT h z - 2 * h4EvalYTCLM hb hT h z +
      4 * h4EvalYCLM hb hT V (bottomClosurePt hb hT z) * h4EvalCLM hb hT h z +
      4 * h4EvalYCLM hb hT h (bottomClosurePt hb hT z) * h4EvalCLM hb hT V z := by rfl

/-- Linearized nonlocal differential operator `L_V(h)` extended by `0` outside `closure R`. -/
def linearizedDiffOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) (x : Plane2) : ℝ :=
  if hx : x ∈ rectCl(b, Ttilde) then linearizedDiffOpOnClosure hb hT V h ⟨x, hx⟩ else 0

/-- Unfolded formula for `linearizedDiffOp`. -/
theorem linearizedDiffOp_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) (x : Plane2) : linearizedDiffOp hb hT V h x =
      if hx : x ∈ rectCl(b, Ttilde) then linearizedDiffOpOnClosure hb hT V h ⟨x, hx⟩
      else 0 := by rfl

/-- Evaluation of `linearizedDiffOp` at `x ∈ closure R`. -/
theorem linearizedDiffOp_of_mem {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) {x : Plane2} (hx : x ∈ rectCl(b, Ttilde)) :
    linearizedDiffOp hb hT V h x = linearizedDiffOpOnClosure hb hT V h ⟨x, hx⟩ := by
  simp only [linearizedDiffOp_def, hx, ↓reduceDIte]

/-- Quadratic remainder `Q(h)(z) = 4 h_y(y, 0) h(z)` of `𝒮` on `closure R`. -/
def quadRemainderOpOnClosure {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) (z : rectCl(b, Ttilde)) : ℝ :=
  4 * h4EvalYCLM hb hT h (bottomClosurePt hb hT z) * h4EvalCLM hb hT h z

/-- Unfolded formula for `quadRemainderOpOnClosure`. -/
theorem quadRemainderOpOnClosure_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) (z : rectCl(b, Ttilde)) : quadRemainderOpOnClosure hb hT h z =
      4 * h4EvalYCLM hb hT h (bottomClosurePt hb hT z) * h4EvalCLM hb hT h z := by rfl

/-- Quadratic remainder operator `Q(h)` extended by `0` outside `closure R`. -/
def quadRemainderOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) (x : Plane2) : ℝ :=
  if hx : x ∈ rectCl(b, Ttilde) then quadRemainderOpOnClosure hb hT h ⟨x, hx⟩ else 0

/-- Unfolded formula for `quadRemainderOp`. -/
theorem quadRemainderOp_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) (x : Plane2) : quadRemainderOp hb hT h x =
      if hx : x ∈ rectCl(b, Ttilde) then quadRemainderOpOnClosure hb hT h ⟨x, hx⟩ else 0 := by rfl

/-- Evaluation of `quadRemainderOp` at `x ∈ closure R`. -/
theorem quadRemainderOp_of_mem {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) {x : Plane2} (hx : x ∈ rectCl(b, Ttilde)) :
    quadRemainderOp hb hT h x = quadRemainderOpOnClosure hb hT h ⟨x, hx⟩ := by
  simp only [quadRemainderOp_def, hx, ↓reduceDIte]

@[simp] theorem nonlinearDiffOpOnClosure_zero {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (z : rectCl(b, Ttilde)) : nonlinearDiffOpOnClosure hb hT 0 z = 0 := by
  rw [nonlinearDiffOpOnClosure_def, map_zero, map_zero, map_zero, map_zero]
  simp [TauCeti.HolderSpace.zero_apply]

@[simp] theorem nonlinearDiffOp_zero {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (x : Plane2) :
    nonlinearDiffOp hb hT 0 x = 0 := by rw [nonlinearDiffOp_def]; split_ifs <;> simp

@[simp] theorem linearizedDiffOp_zero_right {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) (x : Plane2) : linearizedDiffOp hb hT V 0 x = 0 := by
  rw [linearizedDiffOp_def]; split_ifs with hx
  · rw [linearizedDiffOpOnClosure_def, map_zero, map_zero, map_zero, map_zero]
    simp [TauCeti.HolderSpace.zero_apply]
  · rfl

/-- Additivity of `linearizedDiffOp` in the perturbation `h`. -/
theorem linearizedDiffOp_add_right {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h₁ h₂ : rectH(b, Ttilde, 4)) (x : Plane2) :
    linearizedDiffOp hb hT V (h₁ + h₂) x =
      linearizedDiffOp hb hT V h₁ x + linearizedDiffOp hb hT V h₂ x := by
  rw [linearizedDiffOp_def, linearizedDiffOp_def, linearizedDiffOp_def]; split_ifs
  · simp only [linearizedDiffOpOnClosure_def, map_add, TauCeti.HolderSpace.add_apply]; ring
  · ring

/-- Scalar homogeneity of `linearizedDiffOp` in the perturbation `h`. -/
theorem linearizedDiffOp_smul_right {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) (r : ℝ) (h : rectH(b, Ttilde, 4)) (x : Plane2) :
    linearizedDiffOp hb hT V (r • h) x = r * linearizedDiffOp hb hT V h x := by
  rw [linearizedDiffOp_def, linearizedDiffOp_def]; split_ifs
  · simp only [linearizedDiffOpOnClosure_def, map_smul, TauCeti.HolderSpace.smul_apply,
      smul_eq_mul]; ring
  · ring

/-- Subtraction compatibility of `linearizedDiffOp` in the perturbation `h`. -/
theorem linearizedDiffOp_sub_right {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h₁ h₂ : rectH(b, Ttilde, 4)) (x : Plane2) :
    linearizedDiffOp hb hT V (h₁ - h₂) x =
      linearizedDiffOp hb hT V h₁ x - linearizedDiffOp hb hT V h₂ x := by
  rw [sub_eq_add_neg, linearizedDiffOp_add_right, ← neg_one_smul ℝ h₂,
    linearizedDiffOp_smul_right]; ring

@[simp] theorem quadRemainderOp_zero {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (x : Plane2) :
    quadRemainderOp hb hT 0 x = 0 := by
  rw [quadRemainderOp_def]; split_ifs
  · rw [quadRemainderOpOnClosure_def, map_zero, map_zero]; simp [TauCeti.HolderSpace.zero_apply]
  · rfl

/-- Quadratic scaling `Q(r • h) = r² Q(h)` of `quadRemainderOp`. -/
theorem quadRemainderOp_smul {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (r : ℝ) (h : rectH(b, Ttilde, 4)) (x : Plane2) :
    quadRemainderOp hb hT (r • h) x = r ^ 2 * quadRemainderOp hb hT h x := by
  rw [quadRemainderOp_def, quadRemainderOp_def]; split_ifs
  · simp only [quadRemainderOpOnClosure_def, map_smul, TauCeti.HolderSpace.smul_apply,
      smul_eq_mul]; ring
  · ring

/-- Exact second-order algebraic expansion `𝒮(V + h) = 𝒮(V) + L_V(h) + Q(h)`. -/
theorem nonlinearDiffOp_add {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) (x : Plane2) :
    nonlinearDiffOp hb hT (V + h) x =
      nonlinearDiffOp hb hT V x + linearizedDiffOp hb hT V h x + quadRemainderOp hb hT h x := by
  rw [nonlinearDiffOp_def, nonlinearDiffOp_def, linearizedDiffOp_def, quadRemainderOp_def]
  split_ifs
  · simp only [nonlinearDiffOpOnClosure_def, linearizedDiffOpOnClosure_def,
      quadRemainderOpOnClosure_def, map_add, TauCeti.HolderSpace.add_apply]; ring
  · ring

/-- Exact second-order expansion `𝒮(V₂) = 𝒮(V₁) + L_{V₁}(V₂ - V₁) + Q(V₂ - V₁)`. -/
theorem nonlinearDiffOp_sub_expansion {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V₁ V₂ : rectH(b, Ttilde, 4)) (x : Plane2) :
    nonlinearDiffOp hb hT V₂ x = nonlinearDiffOp hb hT V₁ x +
      linearizedDiffOp hb hT V₁ (V₂ - V₁) x + quadRemainderOp hb hT (V₂ - V₁) x := by
  simpa [add_sub_cancel] using nonlinearDiffOp_add hb hT V₁ (V₂ - V₁) x

/-- Continuity of `nonlinearDiffOpOnClosure` on `closure R`. -/
theorem continuous_nonlinearDiffOpOnClosure {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) : Continuous (nonlinearDiffOpOnClosure hb hT V) :=
  ((TauCeti.HolderSpace.continuous (h4EvalYYCLM hb hT V)).sub
    (continuous_const.mul (TauCeti.HolderSpace.continuous (h4EvalYTCLM hb hT V)))).add
    ((continuous_const.mul ((TauCeti.HolderSpace.continuous (h4EvalYCLM hb hT V)).comp
      (continuous_bottomClosurePt hb hT))).mul
      (TauCeti.HolderSpace.continuous (h4EvalCLM hb hT V)))

/-- Continuity of `linearizedDiffOpOnClosure` on `closure R`. -/
theorem continuous_linearizedDiffOpOnClosure {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) : Continuous (linearizedDiffOpOnClosure hb hT V h) :=
  (((TauCeti.HolderSpace.continuous (h4EvalYYCLM hb hT h)).sub
    (continuous_const.mul (TauCeti.HolderSpace.continuous (h4EvalYTCLM hb hT h)))).add
    ((continuous_const.mul ((TauCeti.HolderSpace.continuous (h4EvalYCLM hb hT V)).comp
      (continuous_bottomClosurePt hb hT))).mul
      (TauCeti.HolderSpace.continuous (h4EvalCLM hb hT h)))).add
    ((continuous_const.mul ((TauCeti.HolderSpace.continuous (h4EvalYCLM hb hT h)).comp
      (continuous_bottomClosurePt hb hT))).mul
      (TauCeti.HolderSpace.continuous (h4EvalCLM hb hT V)))

/-- Continuity of `quadRemainderOpOnClosure` on `closure R`. -/
theorem continuous_quadRemainderOpOnClosure {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) : Continuous (quadRemainderOpOnClosure hb hT h) :=
  (continuous_const.mul ((TauCeti.HolderSpace.continuous (h4EvalYCLM hb hT h)).comp
    (continuous_bottomClosurePt hb hT))).mul (TauCeti.HolderSpace.continuous (h4EvalCLM hb hT h))

private theorem continuousOn_of_dite_closure {b Ttilde : ℝ} {g : rectCl(b, Ttilde) → ℝ}
    (hg : Continuous g) :
    ContinuousOn (fun x : Plane2 ↦ if hx : x ∈ rectCl(b, Ttilde) then g ⟨x, hx⟩ else 0)
      rectCl(b, Ttilde) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hg using 1; ext z; simp only [Set.domRestrict_apply, z.2, ↓reduceDIte]

/-- Continuity of `nonlinearDiffOp` on `closure R`. -/
theorem continuousOn_nonlinearDiffOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) : ContinuousOn (nonlinearDiffOp hb hT V) rectCl(b, Ttilde) :=
  continuousOn_of_dite_closure (continuous_nonlinearDiffOpOnClosure hb hT V)

/-- Continuity of `linearizedDiffOp` on `closure R`. -/
theorem continuousOn_linearizedDiffOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) : ContinuousOn (linearizedDiffOp hb hT V h) rectCl(b, Ttilde) :=
  continuousOn_of_dite_closure (continuous_linearizedDiffOpOnClosure hb hT V h)

/-- Continuity of `quadRemainderOp` on `closure R`. -/
theorem continuousOn_quadRemainderOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) : ContinuousOn (quadRemainderOp hb hT h) rectCl(b, Ttilde) :=
  continuousOn_of_dite_closure (continuous_quadRemainderOpOnClosure hb hT h)

private theorem integrableOn_rectOpens_of_continuousOn {b Ttilde : ℝ} {g : Plane2 → ℝ}
    (hg : ContinuousOn g rectCl(b, Ttilde)) : IntegrableOn g (rectOpens b Ttilde) volume :=
  (hg.integrableOn_compact (isCompact_closure_rectOpens b Ttilde)).mono_set subset_closure

/-- Integrability of `nonlinearDiffOp` on `rectOpens b Ttilde`. -/
theorem integrableOn_nonlinearDiffOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) :
    IntegrableOn (nonlinearDiffOp hb hT V) (rectOpens b Ttilde) volume :=
  integrableOn_rectOpens_of_continuousOn (continuousOn_nonlinearDiffOp hb hT V)

/-- Integrability of `linearizedDiffOp` on `rectOpens b Ttilde`. -/
theorem integrableOn_linearizedDiffOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) :
    IntegrableOn (linearizedDiffOp hb hT V h) (rectOpens b Ttilde) volume :=
  integrableOn_rectOpens_of_continuousOn (continuousOn_linearizedDiffOp hb hT V h)

/-- Integrability of `quadRemainderOp` on `rectOpens b Ttilde`. -/
theorem integrableOn_quadRemainderOp {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) :
    IntegrableOn (quadRemainderOp hb hT h) (rectOpens b Ttilde) volume :=
  integrableOn_rectOpens_of_continuousOn (continuousOn_quadRemainderOp hb hT h)

private theorem abs_four_mul_le {a b' A B : ℝ} (hA : 0 ≤ A) (ha : |a| ≤ A) (hb' : |b'| ≤ B) :
    |4 * a * b'| ≤ 4 * A * B := by
  rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb' (abs_nonneg _) (by positivity)

private theorem abs_sub_two_mul_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (u : rectH(b, Ttilde, 4)) (z : rectCl(b, Ttilde)) :
    |h4EvalYYCLM hb hT u z - 2 * h4EvalYTCLM hb hT u z| ≤ 3 * c2EmbedConst hb hT * ‖u‖ := by
  have hu := abs_h4Eval_le_c2EmbedConst hb hT u z
  have h2 : |2 * h4EvalYTCLM hb hT u z| ≤ 2 * (c2EmbedConst hb hT * ‖u‖) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hu.2.2.2.2.1 (by norm_num)
  exact (abs_sub _ _).trans (by linarith [hu.2.2.2.1])

/-- Uniform pointwise bound on `nonlinearDiffOp` from `H⁴(R) ↪ C²(\bar R)`. -/
theorem abs_nonlinearDiffOp_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) (x : Plane2) :
    |nonlinearDiffOp hb hT V x| ≤
      (3 * c2EmbedConst hb hT + 4 * c2EmbedConst hb hT ^ 2 * ‖V‖) * ‖V‖ := by
  have hC := (c2EmbedConst_pos hb hT).le
  rw [nonlinearDiffOp_def]; split_ifs with hx
  · rw [nonlinearDiffOpOnClosure_def]
    exact ((abs_add_le _ _).trans (add_le_add (abs_sub_two_mul_le hb hT V ⟨x, hx⟩)
      (abs_four_mul_le (by positivity)
        (abs_h4Eval_le_c2EmbedConst hb hT V (bottomClosurePt hb hT ⟨x, hx⟩)).2.1
        (abs_h4Eval_le_c2EmbedConst hb hT V ⟨x, hx⟩).1))).trans_eq (by ring)
  · rw [abs_zero]; positivity

/-- Uniform pointwise bound on `nonlinearDiffOp` when `‖V‖ ≤ M`. -/
theorem abs_nonlinearDiffOp_le_of_norm_le {b Ttilde M : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {V : rectH(b, Ttilde, 4)} (hV : ‖V‖ ≤ M) (x : Plane2) :
    |nonlinearDiffOp hb hT V x| ≤
      (3 * c2EmbedConst hb hT + 4 * c2EmbedConst hb hT ^ 2 * M) * M := by
  have hM : 0 ≤ M := (norm_nonneg V).trans hV
  have hC := (c2EmbedConst_pos hb hT).le
  exact (abs_nonlinearDiffOp_le hb hT V x).trans
    (mul_le_mul (by nlinarith) hV (norm_nonneg V) (by positivity))

/-- Uniform pointwise bound on `linearizedDiffOp` from `H⁴(R) ↪ C²(\bar R)`. -/
theorem abs_linearizedDiffOp_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V h : rectH(b, Ttilde, 4)) (x : Plane2) :
    |linearizedDiffOp hb hT V h x| ≤
      (3 * c2EmbedConst hb hT + 8 * c2EmbedConst hb hT ^ 2 * ‖V‖) * ‖h‖ := by
  have hC := (c2EmbedConst_pos hb hT).le
  rw [linearizedDiffOp_def]; split_ifs with hx
  · rw [linearizedDiffOpOnClosure_def]
    exact ((abs_add_three _ _ _).trans (add_le_add (add_le_add (abs_sub_two_mul_le hb hT h ⟨x, hx⟩)
      (abs_four_mul_le (by positivity)
        (abs_h4Eval_le_c2EmbedConst hb hT V (bottomClosurePt hb hT ⟨x, hx⟩)).2.1
        (abs_h4Eval_le_c2EmbedConst hb hT h ⟨x, hx⟩).1))
      (abs_four_mul_le (by positivity)
        (abs_h4Eval_le_c2EmbedConst hb hT h (bottomClosurePt hb hT ⟨x, hx⟩)).2.1
        (abs_h4Eval_le_c2EmbedConst hb hT V ⟨x, hx⟩).1))).trans_eq (by ring)
  · rw [abs_zero]; positivity

/-- Uniform pointwise bound on `quadRemainderOp` from `H⁴(R) ↪ C²(\bar R)`. -/
theorem abs_quadRemainderOp_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (h : rectH(b, Ttilde, 4)) (x : Plane2) :
    |quadRemainderOp hb hT h x| ≤ 4 * c2EmbedConst hb hT ^ 2 * ‖h‖ ^ 2 := by
  have hC := (c2EmbedConst_pos hb hT).le
  rw [quadRemainderOp_def]; split_ifs with hx
  · rw [quadRemainderOpOnClosure_def]
    exact (abs_four_mul_le (by positivity)
      (abs_h4Eval_le_c2EmbedConst hb hT h (bottomClosurePt hb hT ⟨x, hx⟩)).2.1
      (abs_h4Eval_le_c2EmbedConst hb hT h ⟨x, hx⟩).1).trans_eq (by ring)
  · rw [abs_zero]; positivity

/-- Pointwise Lipschitz bound for `linearizedDiffOp` in the base point `V`. -/
theorem abs_linearizedDiffOp_sub_left_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V₁ V₂ h : rectH(b, Ttilde, 4)) (x : Plane2) :
    |linearizedDiffOp hb hT V₁ h x - linearizedDiffOp hb hT V₂ h x| ≤
      8 * c2EmbedConst hb hT ^ 2 * ‖V₁ - V₂‖ * ‖h‖ := by
  have hC := (c2EmbedConst_pos hb hT).le
  rw [linearizedDiffOp_def, linearizedDiffOp_def]; split_ifs with hx
  · let z : rectCl(b, Ttilde) := ⟨x, hx⟩
    have hdiff : linearizedDiffOpOnClosure hb hT V₁ h z - linearizedDiffOpOnClosure hb hT V₂ h z =
        4 * h4EvalYCLM hb hT (V₁ - V₂) (bottomClosurePt hb hT z) * h4EvalCLM hb hT h z +
          4 * h4EvalYCLM hb hT h (bottomClosurePt hb hT z) * h4EvalCLM hb hT (V₁ - V₂) z := by
      simp only [linearizedDiffOpOnClosure_def, map_sub, TauCeti.HolderSpace.sub_apply]; ring
    rw [hdiff]
    exact ((abs_add_le _ _).trans (add_le_add
      (abs_four_mul_le (by positivity)
        (abs_h4Eval_le_c2EmbedConst hb hT (V₁ - V₂) (bottomClosurePt hb hT z)).2.1
        (abs_h4Eval_le_c2EmbedConst hb hT h z).1)
      (abs_four_mul_le (by positivity)
        (abs_h4Eval_le_c2EmbedConst hb hT h (bottomClosurePt hb hT z)).2.1
        (abs_h4Eval_le_c2EmbedConst hb hT (V₁ - V₂) z).1))).trans_eq (by ring)
  · rw [sub_self, abs_zero]; positivity

/-- Local pointwise Lipschitz bound for `nonlinearDiffOp` on `{V | ‖V‖ ≤ M}`. -/
theorem abs_nonlinearDiffOp_sub_le {b Ttilde M : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {V₁ V₂ : rectH(b, Ttilde, 4)} (hV₁ : ‖V₁‖ ≤ M) (hV₂ : ‖V₂‖ ≤ M) (x : Plane2) :
    |nonlinearDiffOp hb hT V₁ x - nonlinearDiffOp hb hT V₂ x| ≤
      (3 * c2EmbedConst hb hT + 8 * c2EmbedConst hb hT ^ 2 * M) * ‖V₁ - V₂‖ := by
  have hM : 0 ≤ M := (norm_nonneg V₁).trans hV₁
  have hC := (c2EmbedConst_pos hb hT).le
  rw [nonlinearDiffOp_def, nonlinearDiffOp_def]; split_ifs with hx
  · let z : rectCl(b, Ttilde) := ⟨x, hx⟩
    have hdiff : nonlinearDiffOpOnClosure hb hT V₁ z - nonlinearDiffOpOnClosure hb hT V₂ z =
        (h4EvalYYCLM hb hT (V₁ - V₂) z - 2 * h4EvalYTCLM hb hT (V₁ - V₂) z) +
          4 * h4EvalYCLM hb hT (V₁ - V₂) (bottomClosurePt hb hT z) * h4EvalCLM hb hT V₁ z +
          4 * h4EvalYCLM hb hT V₂ (bottomClosurePt hb hT z) * h4EvalCLM hb hT (V₁ - V₂) z := by
      simp only [nonlinearDiffOpOnClosure_def, map_sub, TauCeti.HolderSpace.sub_apply]; ring
    rw [hdiff]
    exact ((abs_add_three _ _ _).trans (add_le_add (add_le_add
      (abs_sub_two_mul_le hb hT (V₁ - V₂) z)
      (abs_four_mul_le (by positivity)
        (abs_h4Eval_le_c2EmbedConst hb hT (V₁ - V₂) (bottomClosurePt hb hT z)).2.1
        ((abs_h4Eval_le_c2EmbedConst hb hT V₁ z).1.trans (mul_le_mul_of_nonneg_left hV₁ hC))))
      (abs_four_mul_le (by positivity)
        ((abs_h4Eval_le_c2EmbedConst hb hT V₂ (bottomClosurePt hb hT z)).2.1.trans
          (mul_le_mul_of_nonneg_left hV₂ hC))
        (abs_h4Eval_le_c2EmbedConst hb hT (V₁ - V₂) z).1))).trans_eq (by ring)
  · rw [sub_self, abs_zero]; positivity

/-! ### Classical `C⁴(\bar R)` compatibility and potential recovery `p(y) = 4 V_y(y, 0)` -/

private theorem hasLineDerivAt_fderivWithin_rectOpens {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {k : ℕ} {g : Plane2 → ℝ} (hg : ContDiffOn ℝ (k + 1 : ℕ) g rectCl(b, Ttilde)) (v x : Plane2)
    (hx : x ∈ rectOpens b Ttilde) :
    HasLineDerivAt ℝ g (fderivWithin ℝ g rectCl(b, Ttilde) x v) x v := by
  have hd := (hg.contDiffAt (mem_of_superset ((rectOpens b Ttilde).isOpen.mem_nhds hx)
    subset_closure)).differentiableAt (by simp)
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_closure_rectOpens hb hT x (subset_closure hx)) hd]
  exact hd.hasFDerivAt.hasLineDerivAt v

private theorem deriv_planePt_left_eq_fderivWithin {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {g : Plane2 → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g rectCl(b, Ttilde))
    {y t : ℝ} (hy : y ∈ Ioo 0 b) (ht : t ∈ Icc 0 Ttilde) :
    deriv (fun η ↦ g (planePt η t)) y = fderivWithin ℝ g rectCl(b, Ttilde) (planePt y t) eY := by
  have hz := planePt_mem_closure_rectOpens hb hT (Ioo_subset_Icc_self hy) ht
  have hg_d := (hg.differentiableOn one_ne_zero (planePt y t) hz).hasFDerivWithinAt
  have hpt : HasDerivAt (fun η : ℝ ↦ planePt η t) eY y := by
    have heq : (fun η : ℝ ↦ planePt η t) = fun η : ℝ ↦ planePt 0 t + η • eY := by
      ext η; apply WithLp.ofLp_injective 2; ext
      · change η = 0 + η * 1; ring
      · change t = t + η * 0; ring
    rw [heq]; simpa using ((hasDerivAt_id y).smul_const eY).const_add (planePt 0 t)
  exact ((hg_d.comp_hasDerivWithinAt y hpt.hasDerivWithinAt fun η hη ↦
    planePt_mem_closure_rectOpens hb hT (Ioo_subset_Icc_self hη) ht).hasDerivAt
      (isOpen_Ioo.mem_nhds hy)).deriv

private theorem deriv_planePt_right_eq_fderivWithin {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {g : Plane2 → ℝ} (hg : ContDiffOn ℝ (1 : ℕ) g rectCl(b, Ttilde))
    {y t : ℝ} (hy : y ∈ Icc 0 b) (ht : t ∈ Ioo 0 Ttilde) :
    deriv (fun τ ↦ g (planePt y τ)) t = fderivWithin ℝ g rectCl(b, Ttilde) (planePt y t) eT := by
  have hz := planePt_mem_closure_rectOpens hb hT hy (Ioo_subset_Icc_self ht)
  have hg_d := (hg.differentiableOn one_ne_zero (planePt y t) hz).hasFDerivWithinAt
  have hpt : HasDerivAt (fun τ : ℝ ↦ planePt y τ) eT t := by
    have heq : (fun τ : ℝ ↦ planePt y τ) = fun τ : ℝ ↦ planePt y 0 + τ • eT := by
      ext τ; apply WithLp.ofLp_injective 2; ext
      · change y = y + τ * 0; ring
      · change τ = 0 + τ * 1; ring
    rw [heq]; simpa using ((hasDerivAt_id t).smul_const eT).const_add (planePt y 0)
  exact ((hg_d.comp_hasDerivWithinAt t hpt.hasDerivWithinAt fun τ hτ ↦
    planePt_mem_closure_rectOpens hb hT hy (Ioo_subset_Icc_self hτ)).hasDerivAt
      (isOpen_Ioo.mem_nhds ht)).deriv

private theorem rectHolderEmbed_ofRectContDiffOn {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {g : Plane2 → ℝ} (hg : ContDiffOn ℝ (2 : ℕ) g rectCl(b, Ttilde)) (z : rectCl(b, Ttilde)) :
    rectHolderEmbedCLM hb hT (ofRectContDiffOn b Ttilde 2 g hg) z = g z.1 :=
  rectHolderEmbedCLM_eq_of_continuousOn hb hT _ hg.continuousOn
    (value_ofRectContDiffOn_ae b Ttilde 2 g hg) z

/-- Classical `C⁴(\bar R)` representation of `nonlinearDiffOp` on `R = (0, b) × (0, Ttilde)`. -/
theorem nonlinearDiffOp_ofRectContDiffOn {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (4 : ℕ) f rectCl(b, Ttilde))
    {y t : ℝ} (hy : y ∈ Ioo 0 b) (ht : t ∈ Ioo 0 Ttilde) :
    nonlinearDiffOp hb hT (ofRectContDiffOn b Ttilde 4 f hf) (planePt y t) =
      deriv (deriv (fun η ↦ f (planePt η t))) y -
        2 * deriv (fun τ ↦ deriv (fun η ↦ f (planePt η τ)) y) t +
        4 * deriv (fun η ↦ f (planePt η 0)) y * f (planePt y t) := by
  let s := rectCl(b, Ttilde); have hs_u := uniqueDiffOn_closure_rectOpens hb hT
  let fy : Plane2 → ℝ := fun x ↦ fderivWithin ℝ f s x eY
  let fyy : Plane2 → ℝ := fun x ↦ fderivWithin ℝ fy s x eY
  let fyt : Plane2 → ℝ := fun x ↦ fderivWithin ℝ fy s x eT
  have hfy : ContDiffOn ℝ (3 : ℕ) fy s :=
    (hf.fderivWithin hs_u (m := (3 : ℕ)) (by norm_num)).clm_apply contDiffOn_const
  have hfyy : ContDiffOn ℝ (2 : ℕ) fyy s :=
    (hfy.fderivWithin hs_u (m := (2 : ℕ)) (by norm_num)).clm_apply contDiffOn_const
  have hfyt : ContDiffOn ℝ (2 : ℕ) fyt s :=
    (hfy.fderivWithin hs_u (m := (2 : ℕ)) (by norm_num)).clm_apply contDiffOn_const
  let u := ofRectContDiffOn b Ttilde 4 f hf
  have hpy : partialYCLM (rectOpens b Ttilde) 3 u = ofRectContDiffOn b Ttilde 3 fy hfy :=
    partialYCLM_ofRectContDiffOn b Ttilde 3 hf hfy
      (hasLineDerivAt_fderivWithin_rectOpens hb hT hf eY)
  have hpyy : partialYYCLM (rectOpens b Ttilde) 2 u = ofRectContDiffOn b Ttilde 2 fyy hfyy := by
    rw [partialYYCLM_apply, hpy]; exact partialYCLM_ofRectContDiffOn b Ttilde 2 hfy hfyy
      (hasLineDerivAt_fderivWithin_rectOpens hb hT hfy eY)
  have hpyt : partialYTCLM (rectOpens b Ttilde) 2 u = ofRectContDiffOn b Ttilde 2 fyt hfyt := by
    rw [partialYTCLM_apply, hpy]; exact partialTCLM_ofRectContDiffOn b Ttilde 2 hfy hfyt
      (hasLineDerivAt_fderivWithin_rectOpens hb hT hfy eT)
  have hz := planePt_mem_closure_rectOpens hb hT (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self ht)
  have hev0 : h4EvalCLM hb hT u ⟨planePt y t, hz⟩ = f (planePt y t) := by
    rw [h4EvalCLM_def, ContinuousLinearMap.comp_apply,
      castOrderLECLM_ofRectContDiffOn (by decide : 2 ≤ 4)]
    exact rectHolderEmbed_ofRectContDiffOn hb hT (hf.of_le (by norm_num)) ⟨planePt y t, hz⟩
  have hevy_bot : h4EvalYCLM hb hT u (bottomClosurePt hb hT ⟨planePt y t, hz⟩) =
      fy (planePt y 0) := by
    rw [h4EvalYCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hpy,
      castOrderLECLM_ofRectContDiffOn (by decide : 2 ≤ 3)]
    exact rectHolderEmbed_ofRectContDiffOn hb hT (hfy.of_le (by norm_num)) _
  have hevyy : h4EvalYYCLM hb hT u ⟨planePt y t, hz⟩ = fyy (planePt y t) := by
    rw [h4EvalYYCLM_def, ContinuousLinearMap.comp_apply, hpyy]
    exact rectHolderEmbed_ofRectContDiffOn hb hT hfyy ⟨planePt y t, hz⟩
  have hevyt : h4EvalYTCLM hb hT u ⟨planePt y t, hz⟩ = fyt (planePt y t) := by
    rw [h4EvalYTCLM_def, ContinuousLinearMap.comp_apply, hpyt]
    exact rectHolderEmbed_ofRectContDiffOn hb hT hfyt ⟨planePt y t, hz⟩
  have hdfy0 : fy (planePt y 0) = deriv (fun η ↦ f (planePt η 0)) y :=
    (deriv_planePt_left_eq_fderivWithin hb hT (hf.of_le (by norm_num)) hy ⟨le_rfl, hT.le⟩).symm
  have hdfyy : fyy (planePt y t) = deriv (deriv (fun η ↦ f (planePt η t))) y := by
    rw [(eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) fun η hη ↦
      deriv_planePt_left_eq_fderivWithin hb hT (hf.of_le (by norm_num)) hη
        (Ioo_subset_Icc_self ht)).deriv_eq]
    exact (deriv_planePt_left_eq_fderivWithin hb hT (hfy.of_le (by norm_num)) hy
      (Ioo_subset_Icc_self ht)).symm
  have hdfyt : fyt (planePt y t) = deriv (fun τ ↦ deriv (fun η ↦ f (planePt η τ)) y) t := by
    rw [(eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun τ hτ ↦
      deriv_planePt_left_eq_fderivWithin hb hT (hf.of_le (by norm_num)) hy
        (Ioo_subset_Icc_self hτ)).deriv_eq]
    exact (deriv_planePt_right_eq_fderivWithin hb hT (hfy.of_le (by norm_num))
      (Ioo_subset_Icc_self hy) ht).symm
  rw [nonlinearDiffOp_of_mem hb hT u hz, nonlinearDiffOpOnClosure_def, hevyy, hevyt, hevy_bot,
    hev0, hdfyy, hdfyt, hdfy0]

/-- Equivalence between `nonlinearDiffOp = 0` on `rectOpens b Ttilde` and the classical nonlocal
hyperbolic PDE on `(0, b) × (0, Ttilde)` for `f ∈ C⁴(\bar R)`. -/
theorem nonlinearDiffOp_ofRectContDiffOn_eq_zero_iff {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (4 : ℕ) f rectCl(b, Ttilde)) :
    (∀ x ∈ rectOpens b Ttilde,
      nonlinearDiffOp hb hT (ofRectContDiffOn b Ttilde 4 f hf) x = 0) ↔
      ∀ y ∈ Ioo 0 b, ∀ t ∈ Ioo 0 Ttilde,
        deriv (deriv (fun η ↦ f (planePt η t))) y -
          2 * deriv (fun τ ↦ deriv (fun η ↦ f (planePt η τ)) y) t +
          4 * deriv (fun η ↦ f (planePt η 0)) y * f (planePt y t) = 0 :=
  ⟨fun h y hy t ht ↦ (nonlinearDiffOp_ofRectContDiffOn hb hT hf hy ht).symm.trans
      (h (planePt y t) (planePt_mem_rectOpens.2 ⟨hy, ht⟩)),
    fun h x hx ↦ by
      rw [← planePt_ofLp x, nonlinearDiffOp_ofRectContDiffOn hb hT hf hx.1 hx.2]
      exact h _ hx.1 _ hx.2⟩

/-- Restriction continuous linear map `L²(0, b) →L[ℝ] L²(0, c)` for `c ≤ b`. -/
def restrictEdgeLpCLM {c b : ℝ} (hcb : c ≤ b) : edgeLp(b) →L[ℝ] edgeLp(c) :=
  Lp.LpToLpOfMeasureLeSMul (p := 2) ENNReal.one_ne_top
    (by rw [one_smul]; exact Measure.restrict_mono_set volume (Ioo_subset_Ioo_right hcb))

/-- Almost-everywhere agreement of `restrictEdgeLpCLM` on `Ioo 0 c`. -/
theorem restrictEdgeLpCLM_coeFn {c b : ℝ} (hcb : c ≤ b) (f : edgeLp(b)) :
    (restrictEdgeLpCLM hcb f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 c)] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

/-- Contraction bound `‖restrictEdgeLpCLM hcb f‖ ≤ ‖f‖`. -/
theorem norm_restrictEdgeLpCLM_le {c b : ℝ} (hcb : c ≤ b) (f : edgeLp(b)) :
    ‖restrictEdgeLpCLM hcb f‖ ≤ ‖f‖ := by
  have hop : ‖restrictEdgeLpCLM hcb‖ ≤ 1 :=
    (Lp.norm_LpToLpOfMeasureLeSMul_le _ _).trans_eq (by simp)
  exact ((restrictEdgeLpCLM hcb).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg f)).trans_eq (one_mul _))

/-- Squared `L²(0, c)` norm identity for `restrictEdgeLpCLM`. -/
theorem norm_sq_restrictEdgeLpCLM {c b : ℝ} (hcb : c ≤ b) (f : edgeLp(b)) :
    ‖restrictEdgeLpCLM hcb f‖ ^ 2 = ∫ y in Ioo 0 c, (f y) ^ 2 :=
  (norm_sq_lp_two _).trans
    (integral_congr_ae ((restrictEdgeLpCLM_coeFn hcb f).mono fun _ hy ↦ congrArg (· ^ 2) hy))

/-- Coefficient recovery map `p(y) = 4 V_y(y, 0)` in `L²(0, b)`. -/
def recoveredPotential {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) : edgeLp(b) :=
  (4 : ℝ) • traceBottomCLM hb hT
    (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3) (partialYCLM (rectOpens b Ttilde) 3 V))

/-- Unfolded formula for `recoveredPotential`. -/
theorem recoveredPotential_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) :
    recoveredPotential hb hT V = (4 : ℝ) • traceBottomCLM hb hT
      (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3)
        (partialYCLM (rectOpens b Ttilde) 3 V)) := by rfl

@[simp] theorem recoveredPotential_zero {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    recoveredPotential hb hT 0 = 0 := by
  rw [recoveredPotential_def, map_zero, map_zero, map_zero, smul_zero]

/-- Additivity of `recoveredPotential`. -/
theorem recoveredPotential_add {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V₁ V₂ : rectH(b, Ttilde, 4)) :
    recoveredPotential hb hT (V₁ + V₂) =
      recoveredPotential hb hT V₁ + recoveredPotential hb hT V₂ := by
  rw [recoveredPotential_def, recoveredPotential_def, recoveredPotential_def,
    map_add, map_add, map_add, smul_add]

/-- Subtraction compatibility of `recoveredPotential`. -/
theorem recoveredPotential_sub {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V₁ V₂ : rectH(b, Ttilde, 4)) :
    recoveredPotential hb hT (V₁ - V₂) =
      recoveredPotential hb hT V₁ - recoveredPotential hb hT V₂ := by
  rw [recoveredPotential_def, recoveredPotential_def, recoveredPotential_def,
    map_sub, map_sub, map_sub, smul_sub]

/-- Scalar-multiplication compatibility of `recoveredPotential`. -/
theorem recoveredPotential_smul {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (r : ℝ) (V : rectH(b, Ttilde, 4)) :
    recoveredPotential hb hT (r • V) = r • recoveredPotential hb hT V := by
  rw [recoveredPotential_def, recoveredPotential_def, map_smul, map_smul, map_smul, smul_comm]

/-- Almost-everywhere agreement of `recoveredPotential` with `4 * h4EvalYCLM` along `t = 0`. -/
theorem recoveredPotential_ae_eq {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) :
    (recoveredPotential hb hT V : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 b)] fun y ↦
      if hy : y ∈ Icc 0 b then
        4 * h4EvalYCLM hb hT V
          ⟨planePt y 0, planePt_mem_closure_rectOpens hb hT hy ⟨le_rfl, hT.le⟩⟩
      else 0 := by
  let u₂ := WkpHilbert.castOrderLECLM (by decide : 2 ≤ 3) (partialYCLM (rectOpens b Ttilde) 3 V)
  have hcast : WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u₂ =
      WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3) (partialYCLM (rectOpens b Ttilde) 3 V) :=
    DFunLike.congr_fun (WkpHilbert.castOrderLECLM_trans (Ω := rectOpens b Ttilde)
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)) _
  rw [recoveredPotential_def, ← hcast]
  filter_upwards [Lp.coeFn_smul (4 : ℝ) (traceBottomCLM hb hT
      (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u₂)),
    traceBottomCLM_eq_rectHolderEmbedCLM_ae hb hT u₂] with y hsm htr
  rw [hsm, Pi.smul_apply, smul_eq_mul, htr]
  split_ifs with hy
  · rw [h4EvalYCLM_def]; rfl
  · ring

/-- Classical `C⁴(\bar R)` slice agreement of `recoveredPotential` on `(0, b)`. -/
theorem recoveredPotential_ofRectContDiffOn_ae {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    {f : Plane2 → ℝ} (hf : ContDiffOn ℝ (4 : ℕ) f rectCl(b, Ttilde)) :
    (recoveredPotential hb hT (ofRectContDiffOn b Ttilde 4 f hf) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 b)] fun y ↦ 4 * deriv (fun η ↦ f (planePt η 0)) y := by
  let fy : Plane2 → ℝ := fun x ↦ fderivWithin ℝ f rectCl(b, Ttilde) x eY
  have hfy : ContDiffOn ℝ (3 : ℕ) fy rectCl(b, Ttilde) :=
    (hf.fderivWithin (uniqueDiffOn_closure_rectOpens hb hT)
      (m := (3 : ℕ)) (by norm_num)).clm_apply contDiffOn_const
  have hpy : partialYCLM (rectOpens b Ttilde) 3 (ofRectContDiffOn b Ttilde 4 f hf) =
      ofRectContDiffOn b Ttilde 3 fy hfy :=
    partialYCLM_ofRectContDiffOn b Ttilde 3 hf hfy
      (hasLineDerivAt_fderivWithin_rectOpens hb hT hf eY)
  rw [recoveredPotential_def, hpy, castOrderLECLM_ofRectContDiffOn (by decide : 1 ≤ 3)]
  filter_upwards [Lp.coeFn_smul (4 : ℝ) (traceBottomCLM hb hT
      (ofRectContDiffOn b Ttilde 1 fy (hfy.of_le (by norm_num)))),
    traceBottomCLM_ofRectContDiffOn_ae hb hT (hfy.of_le (by norm_num)),
    ae_restrict_mem measurableSet_Ioo] with y hsm htr hy
  rw [hsm, Pi.smul_apply, smul_eq_mul, htr,
    deriv_planePt_left_eq_fderivWithin hb hT (hf.of_le (by norm_num)) hy ⟨le_rfl, hT.le⟩]

/-- Global `L²(0, b)` norm bound `‖recoveredPotential V‖ ≤ 4 √(Ttilde⁻¹ + 1) ‖V‖`. -/
theorem norm_recoveredPotential_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (V : rectH(b, Ttilde, 4)) :
    ‖recoveredPotential hb hT V‖ ≤ 4 * Real.sqrt (Ttilde⁻¹ + 1) * ‖V‖ := by
  rw [recoveredPotential_def, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_traceBottomCLM_le hb hT _).trans ?_) (by norm_num)
  exact mul_le_mul_of_nonneg_left
    ((WkpHilbert.norm_castOrderLECLM_le _ _).trans (norm_partialYCLM_le V))
    (Real.sqrt_nonneg _)

/-- Sub-interval `L²(0, c)` norm bound on `recoveredPotential` by `‖V‖_{H⁴(R)}` (`c ≤ b`). -/
theorem norm_restrictEdgeLpCLM_recoveredPotential_le {b Ttilde c : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hcb : c ≤ b) (V : rectH(b, Ttilde, 4)) :
    ‖restrictEdgeLpCLM hcb (recoveredPotential hb hT V)‖ ≤ 4 * Real.sqrt (Ttilde⁻¹ + 1) * ‖V‖ :=
  (norm_restrictEdgeLpCLM_le hcb _).trans (norm_recoveredPotential_le hb hT V)

/-- Sub-interval `L²(0, c)` norm bound on `recoveredPotential` by the restricted `H¹(0, c)` bottom
trace norm (`c ≤ b`). -/
theorem norm_restrictEdgeLpCLM_recoveredPotential_le_traceBottomH1 {b Ttilde c : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (hcb : c ≤ b) (V : rectH(b, Ttilde, 4)) :
    ‖restrictEdgeLpCLM hcb (recoveredPotential hb hT V)‖ ≤
      4 * ‖WkpHilbert.restrictCLM (intervalOpens_le_right hcb) 1
        (traceBottomH1CLM hb hT (WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4) V))‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  let u₂ := WkpHilbert.castOrderLECLM (by decide : 2 ≤ 4) V
  rw [mul_pow, norm_sq_restrictEdgeLpCLM hcb, norm_sq_restrict_traceBottomH1CLM hb hT hcb u₂,
    show partialYCLM (rectOpens b Ttilde) 1 u₂ =
      WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3) (partialYCLM (rectOpens b Ttilde) 3 V) by
      simpa [u₂, partialYCLM_def] using (castOrderLECLM_lineDerivCLM (by decide : 1 ≤ 3) eY V).symm]
  let g₁ := traceBottomCLM hb hT (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 2) u₂)
  let g₂ := traceBottomCLM hb hT
    (WkpHilbert.castOrderLECLM (by decide : 1 ≤ 3) (partialYCLM (rectOpens b Ttilde) 3 V))
  have hsm_ae : ((recoveredPotential hb hT V : ℝ → ℝ)) =ᵐ[volume.restrict (Ioo 0 c)]
      fun y ↦ 4 * g₂ y := by
    rw [recoveredPotential_def]
    exact (Lp.coeFn_smul (4 : ℝ) g₂).filter_mono
      (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo_right hcb)))
  have hae2 : (fun y ↦ (recoveredPotential hb hT V y) ^ 2) =ᵐ[volume.restrict (Ioo 0 c)]
      fun y ↦ (4 : ℝ) ^ 2 * (g₂ y) ^ 2 :=
    hsm_ae.mono fun y (hy : recoveredPotential hb hT V y = 4 * g₂ y) ↦ by dsimp only; rw [hy]; ring
  have hi1 : IntegrableOn (fun y ↦ (g₁ y) ^ 2) (Ioo 0 b) volume := (Lp.memLp g₁).integrable_sq
  have hi2 : IntegrableOn (fun y ↦ (g₂ y) ^ 2) (Ioo 0 b) volume := (Lp.memLp g₂).integrable_sq
  rw [integral_congr_ae hae2, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi2.mono_set (Ioo_subset_Ioo_right hcb))
    ((hi1.add hi2).mono_set (Ioo_subset_Ioo_right hcb)) measurableSet_Ioo
    fun _ _ ↦ le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-! ### Weighted Tikhonov cost functional, Fréchet derivative, and `H₀⁴(R)` Riesz gradient -/

/-- Real Lebesgue area `volume.real (rectOpens b Ttilde) = b * Ttilde`. -/
theorem volume_real_rectOpens {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) :
    volume.real (rectOpens b Ttilde : Set Plane2) = b * Ttilde := by
  have h1 : (∫ _ in (rectOpens b Ttilde : Set Plane2), (1 : ℝ)) =
      volume.real (rectOpens b Ttilde : Set Plane2) := by simp
  rw [← h1, integral_rectOpens_eq_iterated_yt
    (integrableOn_rectOpens_of_continuousOn (continuousOn_const (c := (1 : ℝ))))]
  simp [Real.volume_real_Ioo, max_eq_left hb.le, max_eq_left hT.le]

/-- Uniform upper bound on `carlemanWeight β lam` over `closure R`. -/
theorem carlemanWeight_le_exp_on_closure {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam : ℝ) {x : Plane2} (hx : x ∈ rectCl(b, Ttilde)) :
    carlemanWeight β lam x ≤ Real.exp (2 * |lam| * (b + |β| * Ttilde)) := by
  have hmem := (Set.ext_iff.1 (closure_rectOpens_eq hb hT) x).1 hx
  set y := (WithLp.ofLp x).1; set t := (WithLp.ofLp x).2
  rw [← planePt_ofLp x, carlemanWeight_planePt]; refine Real.exp_le_exp.2 ?_
  have hy_abs : |y| ≤ b := abs_le.2 ⟨by linarith [hmem.1.1], hmem.1.2⟩
  have ht_abs : |t| ≤ Ttilde := abs_le.2 ⟨by linarith [hmem.2.1], hmem.2.2⟩
  have hbt : |y + β * t| ≤ b + |β| * Ttilde := (abs_add_le y (β * t)).trans <| by
    rw [abs_mul]; exact add_le_add hy_abs (mul_le_mul_of_nonneg_left ht_abs (abs_nonneg β))
  calc -2 * lam * (y + β * t) ≤ |-2 * lam * (y + β * t)| := le_abs_self _
    _ = 2 * |lam| * |y + β * t| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * |lam| * (b + |β| * Ttilde) := mul_le_mul_of_nonneg_left hbt (by positivity)

/-- Integrability of `(nonlinearDiffOp V)² * carlemanWeight` on `rectOpens b Ttilde`. -/
theorem integrableOn_nonlinearDiffOp_sq_mul_carlemanWeight {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (β lam : ℝ) (V : rectH(b, Ttilde, 4)) :
    IntegrableOn (fun x ↦ (nonlinearDiffOp hb hT V x) ^ 2 * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume :=
  integrableOn_rectOpens_of_continuousOn (((continuousOn_nonlinearDiffOp hb hT V).pow 2).mul
    (contDiff_carlemanWeight β lam).continuous.continuousOn)

/-- Carleman-weighted Tikhonov cost functional
`J_{λ, γ}(V) = ∫_R (𝒮(V))² ψ_λ dx + γ ‖V‖_{H⁴(R)}²`. -/
def tikhonovCost {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ)
    (V : rectH(b, Ttilde, 4)) : ℝ :=
  (∫ x in (rectOpens b Ttilde : Set Plane2),
    (nonlinearDiffOp hb hT V x) ^ 2 * carlemanWeight β lam x) + γ * ‖V‖ ^ 2

/-- Unfolded formula for `tikhonovCost`. -/
theorem tikhonovCost_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ)
    (V : rectH(b, Ttilde, 4)) :
    tikhonovCost hb hT β lam γ V =
      (∫ x in (rectOpens b Ttilde : Set Plane2),
        (nonlinearDiffOp hb hT V x) ^ 2 * carlemanWeight β lam x) + γ * ‖V‖ ^ 2 := by rfl

@[simp] theorem tikhonovCost_zero {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ) :
    tikhonovCost hb hT β lam γ 0 = 0 := by rw [tikhonovCost_def]; simp

/-- Nonnegativity of `tikhonovCost` for `0 ≤ γ`. -/
theorem tikhonovCost_nonneg {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (V : rectH(b, Ttilde, 4)) : 0 ≤ tikhonovCost hb hT β lam γ V := by
  rw [tikhonovCost_def]
  exact add_nonneg (setIntegral_nonneg (rectOpens b Ttilde).isOpen.measurableSet
    fun x _ ↦ mul_nonneg (sq_nonneg _) (carlemanWeight_pos β lam x).le)
    (mul_nonneg hγ (sq_nonneg _))

/-- Reduction of `tikhonovCost` to `γ ‖V‖²` when `𝒮(V) = 0` on `rectOpens b Ttilde`. -/
theorem tikhonovCost_eq_gamma_norm_sq_of_nonlinearDiffOp_eq_zero {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ) {V : rectH(b, Ttilde, 4)}
    (hV : ∀ x ∈ rectOpens b Ttilde, nonlinearDiffOp hb hT V x = 0) :
    tikhonovCost hb hT β lam γ V = γ * ‖V‖ ^ 2 := by
  rw [tikhonovCost_def, setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
    rw [hV x hx, sq, zero_mul, zero_mul], zero_add]

private theorem integrableOn_nonlinear_mul_linearized {b Ttilde : ℝ}
    (hb : 0 < b) (hT : 0 < Ttilde) (β lam : ℝ) (V h : rectH(b, Ttilde, 4)) :
    IntegrableOn
      (fun x ↦ nonlinearDiffOp hb hT V x * linearizedDiffOp hb hT V h x * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume :=
  integrableOn_rectOpens_of_continuousOn
    (((continuousOn_nonlinearDiffOp hb hT V).mul (continuousOn_linearizedDiffOp hb hT V h)).mul
      (contDiff_carlemanWeight β lam).continuous.continuousOn)

private def tikhonovIntegralFDerivCLM {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam : ℝ) (V : rectH(b, Ttilde, 4)) : rectH(b, Ttilde, 4) →L[ℝ] ℝ :=
  let C := c2EmbedConst hb hT
  let W := Real.exp (2 * |lam| * (b + |β| * Ttilde))
  let K := ((3 * C + 4 * C ^ 2 * ‖V‖) * ‖V‖) * (3 * C + 8 * C ^ 2 * ‖V‖) * W * (b * Ttilde)
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x in (rectOpens b Ttilde : Set Plane2),
        nonlinearDiffOp hb hT V x * linearizedDiffOp hb hT V h x * carlemanWeight β lam x
      map_add' := fun h₁ h₂ ↦ by
        simp_rw [linearizedDiffOp_add_right, mul_add, add_mul]
        exact integral_add (integrableOn_nonlinear_mul_linearized hb hT β lam V h₁)
          (integrableOn_nonlinear_mul_linearized hb hT β lam V h₂)
      map_smul' := fun r h ↦ by
        rw [RingHom.id_apply]
        have hc : ∀ x, nonlinearDiffOp hb hT V x * linearizedDiffOp hb hT V (r • h) x *
            carlemanWeight β lam x =
          r * (nonlinearDiffOp hb hT V x * linearizedDiffOp hb hT V h x *
            carlemanWeight β lam x) := fun x ↦ by rw [linearizedDiffOp_smul_right]; ring
        simp_rw [hc]; exact integral_const_mul r _ }
    K fun h ↦ by
      have hC := (c2EmbedConst_pos hb hT).le
      have h1 := norm_setIntegral_le_of_norm_le_const
        ((isBounded_rectOpens b Ttilde).measure_lt_top (μ := volume))
        (f := fun x ↦
          nonlinearDiffOp hb hT V x * linearizedDiffOp hb hT V h x * carlemanWeight β lam x)
        (C := ((3 * C + 4 * C ^ 2 * ‖V‖) * ‖V‖) * ((3 * C + 8 * C ^ 2 * ‖V‖) * ‖h‖) * W)
        fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (carlemanWeight_pos β lam x)]
          exact mul_le_mul
            (mul_le_mul (abs_nonlinearDiffOp_le hb hT V x) (abs_linearizedDiffOp_le hb hT V h x)
              (abs_nonneg _) (by positivity))
            (carlemanWeight_le_exp_on_closure hb hT β lam (subset_closure hx))
            (carlemanWeight_pos β lam x).le (by positivity)
      rw [volume_real_rectOpens hb hT] at h1; exact h1.trans_eq (by dsimp only [K]; ring)

/-- Fréchet derivative `J'_{λ, γ}(V) : H⁴(R) →L[ℝ] ℝ` of `tikhonovCost` at `V`. -/
def tikhonovFDeriv {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ)
    (V : rectH(b, Ttilde, 4)) : rectH(b, Ttilde, 4) →L[ℝ] ℝ :=
  (2 : ℝ) • tikhonovIntegralFDerivCLM hb hT β lam V + (2 * γ) • innerSL ℝ V

@[simp] theorem tikhonovFDeriv_apply {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (V h : rectH(b, Ttilde, 4)) :
    tikhonovFDeriv hb hT β lam γ V h =
      2 * (∫ x in (rectOpens b Ttilde : Set Plane2),
        nonlinearDiffOp hb hT V x * linearizedDiffOp hb hT V h x * carlemanWeight β lam x) +
      2 * γ * ⟪V, h⟫_ℝ := by rfl

@[simp] theorem tikhonovFDeriv_zero {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) : tikhonovFDeriv hb hT β lam γ 0 = 0 := by ext h; simp

/-- Integrability of the Bregman integrand on `rectOpens b Ttilde`. -/
theorem integrableOn_bregmanIntegrand {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam : ℝ) (V h : rectH(b, Ttilde, 4)) :
    IntegrableOn (fun x ↦
      ((linearizedDiffOp hb hT V h x + quadRemainderOp hb hT h x) ^ 2 +
        2 * nonlinearDiffOp hb hT V x * quadRemainderOp hb hT h x) * carlemanWeight β lam x)
      (rectOpens b Ttilde) volume :=
  integrableOn_rectOpens_of_continuousOn
    (((((continuousOn_linearizedDiffOp hb hT V h).add
        (continuousOn_quadRemainderOp hb hT h)).pow 2).add
      ((continuousOn_const.mul (continuousOn_nonlinearDiffOp hb hT V)).mul
        (continuousOn_quadRemainderOp hb hT h))).mul
      (contDiff_carlemanWeight β lam).continuous.continuousOn)

/-- Exact second-order Bregman identity for `tikhonovCost` at `V + h`. -/
theorem tikhonovCost_add_sub {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (V h : rectH(b, Ttilde, 4)) :
    tikhonovCost hb hT β lam γ (V + h) - tikhonovCost hb hT β lam γ V -
        tikhonovFDeriv hb hT β lam γ V h =
      (∫ x in (rectOpens b Ttilde : Set Plane2),
        ((linearizedDiffOp hb hT V h x + quadRemainderOp hb hT h x) ^ 2 +
          2 * nonlinearDiffOp hb hT V x * quadRemainderOp hb hT h x) * carlemanWeight β lam x) +
      γ * ‖h‖ ^ 2 := by
  have hi1 := integrableOn_nonlinearDiffOp_sq_mul_carlemanWeight hb hT β lam (V + h)
  have hi2 := integrableOn_nonlinearDiffOp_sq_mul_carlemanWeight hb hT β lam V
  have hi12 : IntegrableOn (fun x ↦ (nonlinearDiffOp hb hT (V + h) x) ^ 2 * carlemanWeight β lam x -
      (nonlinearDiffOp hb hT V x) ^ 2 * carlemanWeight β lam x) (rectOpens b Ttilde) volume :=
    hi1.sub hi2
  have hi3 := (integrableOn_nonlinear_mul_linearized hb hT β lam V h).const_mul 2
  rw [tikhonovCost_def, tikhonovCost_def, tikhonovFDeriv_apply, ← integral_const_mul]
  have hnorm : γ * ‖V + h‖ ^ 2 - γ * ‖V‖ ^ 2 - 2 * γ * ⟪V, h⟫_ℝ = γ * ‖h‖ ^ 2 := by
    rw [norm_add_sq_real]; ring
  rw [show ∀ a b₁ c d e f : ℝ, (a + b₁) - (c + d) - (e + f) = (a - c - e) + (b₁ - d - f) by
    intros; ring, hnorm, ← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
  congr 1
  exact setIntegral_congr_fun (rectOpens b Ttilde).isOpen.measurableSet fun x _ ↦ by
    rw [nonlinearDiffOp_add]; ring

/-- Exact Bregman identity for `tikhonovCost` at arbitrary `V₁, V₂ ∈ H⁴(R)`. -/
theorem tikhonovCost_bregman_eq {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (V₁ V₂ : rectH(b, Ttilde, 4)) :
    tikhonovCost hb hT β lam γ V₂ - tikhonovCost hb hT β lam γ V₁ -
        tikhonovFDeriv hb hT β lam γ V₁ (V₂ - V₁) =
      (∫ x in (rectOpens b Ttilde : Set Plane2),
        ((linearizedDiffOp hb hT V₁ (V₂ - V₁) x + quadRemainderOp hb hT (V₂ - V₁) x) ^ 2 +
          2 * nonlinearDiffOp hb hT V₁ x * quadRemainderOp hb hT (V₂ - V₁) x) *
          carlemanWeight β lam x) +
      γ * ‖V₂ - V₁‖ ^ 2 := by
  simpa [add_sub_cancel] using tikhonovCost_add_sub hb hT β lam γ V₁ (V₂ - V₁)

/-- Genuine Fréchet differentiability of `tikhonovCost` on all of `H⁴(R)`. -/
theorem hasFDerivAt_tikhonovCost {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (V : rectH(b, Ttilde, 4)) :
    HasFDerivAt (tikhonovCost hb hT β lam γ) (tikhonovFDeriv hb hT β lam γ V) V := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C := c2EmbedConst hb hT; have hC := (c2EmbedConst_pos hb hT).le
  let CS := (3 * C + 4 * C ^ 2 * ‖V‖) * ‖V‖; let CL := 3 * C + 8 * C ^ 2 * ‖V‖
  let W := Real.exp (2 * |lam| * (b + |β| * Ttilde))
  let K := ((CL + 4 * C ^ 2) ^ 2 + 8 * CS * C ^ 2) * W * (b * Ttilde) + |γ|
  have hBigO : (fun h ↦ tikhonovCost hb hT β lam γ (V + h) - tikhonovCost hb hT β lam γ V -
      tikhonovFDeriv hb hT β lam γ V h) =O[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.ball_mem_nhds (0 : rectH(b, Ttilde, 4)) zero_lt_one] with h hh
    have hh1 : ‖h‖ ≤ 1 := (mem_ball_zero_iff.1 hh).le
    rw [tikhonovCost_add_sub, Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    have hint_le : ‖∫ x in (rectOpens b Ttilde : Set Plane2),
          ((linearizedDiffOp hb hT V h x + quadRemainderOp hb hT h x) ^ 2 +
            2 * nonlinearDiffOp hb hT V x * quadRemainderOp hb hT h x) *
            carlemanWeight β lam x‖ ≤
        (((CL + 4 * C ^ 2) ^ 2 + 8 * CS * C ^ 2) * W * ‖h‖ ^ 2) * (b * Ttilde) := by
      rw [← volume_real_rectOpens hb hT]
      refine norm_setIntegral_le_of_norm_le_const (isBounded_rectOpens b Ttilde).measure_lt_top
        fun x hx ↦ ?_
      have hL := abs_linearizedDiffOp_le hb hT V h x
      have hQ := abs_quadRemainderOp_le hb hT h x
      have hS := abs_nonlinearDiffOp_le hb hT V x
      have hQ1 : |quadRemainderOp hb hT h x| ≤ 4 * C ^ 2 * ‖h‖ := hQ.trans <| by
        dsimp only [C]; rw [sq ‖h‖, ← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hh1
      have hLQ_sq : (linearizedDiffOp hb hT V h x + quadRemainderOp hb hT h x) ^ 2 ≤
          (CL + 4 * C ^ 2) ^ 2 * ‖h‖ ^ 2 := by
        have h2 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
          ((abs_add_le _ _).trans (add_le_add hL hQ1))
        rw [sq_abs] at h2; exact h2.trans_eq (by dsimp only [CL, C]; ring)
      have hSQ : |2 * nonlinearDiffOp hb hT V x * quadRemainderOp hb hT h x| ≤
          8 * CS * C ^ 2 * ‖h‖ ^ 2 := by
        rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul hS hQ (abs_nonneg _) (by positivity))
          (by norm_num)).trans_eq (by dsimp only [CS]; ring)
      have hsum_abs : |(linearizedDiffOp hb hT V h x + quadRemainderOp hb hT h x) ^ 2 +
            2 * nonlinearDiffOp hb hT V x * quadRemainderOp hb hT h x| ≤
          ((CL + 4 * C ^ 2) ^ 2 + 8 * CS * C ^ 2) * ‖h‖ ^ 2 := by
        refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (sq_nonneg _)]
        exact (add_le_add hLQ_sq hSQ).trans_eq (by ring)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (carlemanWeight_pos β lam x)]
      exact (mul_le_mul hsum_abs
        (carlemanWeight_le_exp_on_closure hb hT β lam (subset_closure hx))
        (carlemanWeight_pos β lam x).le (by positivity)).trans_eq (by ring)
    have hγ_le : ‖γ * ‖h‖ ^ 2‖ ≤ |γ| * ‖h‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖)]
    exact (norm_add_le _ _).trans ((add_le_add hint_le hγ_le).trans_eq (by dsimp only [K]; ring))
  exact hBigO.trans_isLittleO <| isLittleO_iff.2 fun c hc ↦
    eventually_of_mem (Metric.ball_mem_nhds 0 hc) fun h hh ↦ by
      rw [mem_ball_zero_iff] at hh; rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
      exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Identification of `fderiv` of `tikhonovCost` with `tikhonovFDeriv`. -/
theorem fderiv_tikhonovCost {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (V : rectH(b, Ttilde, 4)) :
    fderiv ℝ (tikhonovCost hb hT β lam γ) V = tikhonovFDeriv hb hT β lam γ V :=
  (hasFDerivAt_tikhonovCost hb hT β lam γ V).fderiv

/-- Global Fréchet differentiability of `tikhonovCost` on `H⁴(R)`. -/
theorem differentiable_tikhonovCost {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) : Differentiable ℝ (tikhonovCost hb hT β lam γ) :=
  fun V ↦ (hasFDerivAt_tikhonovCost hb hT β lam γ V).differentiableAt

/-- Continuity of `tikhonovCost` on `H⁴(R)`. -/
theorem continuous_tikhonovCost {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) : Continuous (tikhonovCost hb hT β lam γ) :=
  (differentiable_tikhonovCost hb hT β lam γ).continuous

/-- Riesz gradient in `H₀⁴(R)` representing the restriction of `tikhonovFDeriv` to `H₀⁴(R)`. -/
def tikhonovGrad {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ)
    (V : rectH(b, Ttilde, 4)) : rectH(b, Ttilde, 4) :=
  ((InnerProductSpace.toDual ℝ (h04Submodule hb hT)).symm
    ((tikhonovFDeriv hb hT β lam γ V).comp (h04Submodule hb hT).subtypeL) : rectH(b, Ttilde, 4))

/-- Unfolded formula for `tikhonovGrad`. -/
theorem tikhonovGrad_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ : ℝ)
    (V : rectH(b, Ttilde, 4)) :
    tikhonovGrad hb hT β lam γ V =
      ((InnerProductSpace.toDual ℝ (h04Submodule hb hT)).symm
        ((tikhonovFDeriv hb hT β lam γ V).comp (h04Submodule hb hT).subtypeL) :
        rectH(b, Ttilde, 4)) := by rfl

/-- Membership `tikhonovGrad V ∈ H₀⁴(R)`. -/
theorem tikhonovGrad_mem_h04Submodule {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (V : rectH(b, Ttilde, 4)) :
    tikhonovGrad hb hT β lam γ V ∈ h04Submodule hb hT := Subtype.prop _

/-- Riesz representation identity `⟪tikhonovGrad V, h⟫ = tikhonovFDeriv V h` for `h ∈ H₀⁴(R)`. -/
theorem inner_tikhonovGrad_eq {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (V : rectH(b, Ttilde, 4)) {h : rectH(b, Ttilde, 4)}
    (hh : h ∈ h04Submodule hb hT) :
    ⟪tikhonovGrad hb hT β lam γ V, h⟫_ℝ = tikhonovFDeriv hb hT β lam γ V h := by
  let h₀ : h04Submodule hb hT := ⟨h, hh⟩
  rw [tikhonovGrad_def]
  exact (Submodule.coe_inner (h04Submodule hb hT) _ h₀).symm.trans
    (InnerProductSpace.toDual_symm_apply (x := h₀))

@[simp] theorem tikhonovGrad_zero {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) : tikhonovGrad hb hT β lam γ 0 = 0 := by
  have h0 := inner_tikhonovGrad_eq hb hT β lam γ 0 (tikhonovGrad_mem_h04Submodule hb hT β lam γ 0)
  rw [real_inner_self_eq_norm_sq, tikhonovFDeriv_zero, zero_apply] at h0
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)

/-- Exact Bregman identity in inner-product form when `V₂ - V₁ ∈ H₀⁴(R)`. -/
theorem tikhonovCost_bregman_inner_eq {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) {V₁ V₂ : rectH(b, Ttilde, 4)} (hh : V₂ - V₁ ∈ h04Submodule hb hT) :
    tikhonovCost hb hT β lam γ V₂ - tikhonovCost hb hT β lam γ V₁ -
        ⟪tikhonovGrad hb hT β lam γ V₁, V₂ - V₁⟫_ℝ =
      (∫ x in (rectOpens b Ttilde : Set Plane2),
        ((linearizedDiffOp hb hT V₁ (V₂ - V₁) x + quadRemainderOp hb hT (V₂ - V₁) x) ^ 2 +
          2 * nonlinearDiffOp hb hT V₁ x * quadRemainderOp hb hT (V₂ - V₁) x) *
          carlemanWeight β lam x) +
      γ * ‖V₂ - V₁‖ ^ 2 := by
  rw [inner_tikhonovGrad_eq hb hT β lam γ V₁ hh, tikhonovCost_bregman_eq]

/-- Contraction bound bounding `‖tikhonovGrad V₁ - tikhonovGrad V₂‖` by the operator-norm
difference of `tikhonovFDeriv`. -/
theorem norm_tikhonovGrad_sub_le_fderiv {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ : ℝ) (V₁ V₂ : rectH(b, Ttilde, 4)) :
    ‖tikhonovGrad hb hT β lam γ V₁ - tikhonovGrad hb hT β lam γ V₂‖ ≤
      ‖tikhonovFDeriv hb hT β lam γ V₁ - tikhonovFDeriv hb hT β lam γ V₂‖ := by
  set d := tikhonovGrad hb hT β lam γ V₁ - tikhonovGrad hb hT β lam γ V₂
  have hd_mem : d ∈ h04Submodule hb hT := (h04Submodule hb hT).sub_mem
    (tikhonovGrad_mem_h04Submodule hb hT β lam γ V₁)
    (tikhonovGrad_mem_h04Submodule hb hT β lam γ V₂)
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0]; exact norm_nonneg (tikhonovFDeriv hb hT β lam γ V₁ - tikhonovFDeriv hb hT β lam γ V₂)
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
    refine le_of_mul_le_mul_right ?_ hd_pos
    let L := tikhonovFDeriv hb hT β lam γ V₁ - tikhonovFDeriv hb hT β lam γ V₂
    have hsub : tikhonovFDeriv hb hT β lam γ V₁ d - tikhonovFDeriv hb hT β lam γ V₂ d = L d := rfl
    rw [← sq, ← real_inner_self_eq_norm_sq d, inner_sub_left,
      inner_tikhonovGrad_eq hb hT β lam γ V₁ hd_mem,
      inner_tikhonovGrad_eq hb hT β lam γ V₂ hd_mem, hsub]
    exact (le_abs_self (L d)).trans ((Real.norm_eq_abs (L d)).symm.trans_le (L.le_opNorm d))

/-! ### Lipschitz continuity of `J'_{λ, γ}` on `\overline{B(M, q₀, q₁)}` -/

/-- Explicit Lipschitz constant for `tikhonovGrad` and `tikhonovFDeriv` on `{V | ‖V‖ ≤ M}`. -/
def tikhonovGradLipConst {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde) (β lam γ M : ℝ) : ℝ :=
  let C := c2EmbedConst hb hT
  2 * b * Ttilde * Real.exp (2 * lam * (b + |β| * Ttilde)) *
    ((3 * C + 8 * C ^ 2 * M) ^ 2 + 8 * C ^ 2 * (3 * C + 4 * C ^ 2 * M) * M) + 2 * γ

/-- Unfolded formula for `tikhonovGradLipConst`. -/
theorem tikhonovGradLipConst_def {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam γ M : ℝ) :
    tikhonovGradLipConst hb hT β lam γ M =
      let C := c2EmbedConst hb hT
      2 * b * Ttilde * Real.exp (2 * lam * (b + |β| * Ttilde)) *
        ((3 * C + 8 * C ^ 2 * M) ^ 2 + 8 * C ^ 2 * (3 * C + 4 * C ^ 2 * M) * M) + 2 * γ := by rfl

/-- Strict positivity of `tikhonovGradLipConst` for `0 ≤ γ` and `0 ≤ M`. -/
theorem tikhonovGradLipConst_pos_of_nonneg {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam : ℝ) {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M) :
    0 < tikhonovGradLipConst hb hT β lam γ M := by
  have hC := c2EmbedConst_pos hb hT
  have h3 : 0 < 3 * c2EmbedConst hb hT + 8 * c2EmbedConst hb hT ^ 2 * M := by positivity
  rw [tikhonovGradLipConst_def]; dsimp only; positivity

/-- Strict positivity of `tikhonovGradLipConst` for `0 < γ` and `0 < M`. -/
theorem tikhonovGradLipConst_pos {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β lam : ℝ) {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) :
    0 < tikhonovGradLipConst hb hT β lam γ M :=
  tikhonovGradLipConst_pos_of_nonneg hb hT β lam hγ.le hM.le

/-- Explicit Lipschitz bound for `tikhonovFDeriv` on `{V | ‖V‖ ≤ M}` when `0 ≤ lam` and `0 ≤ γ`. -/
theorem norm_tikhonovFDeriv_sub_le_of_norm_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β : ℝ) {lam γ M : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    {V₁ V₂ : rectH(b, Ttilde, 4)} (hV₁ : ‖V₁‖ ≤ M) (hV₂ : ‖V₂‖ ≤ M) :
    ‖tikhonovFDeriv hb hT β lam γ V₁ - tikhonovFDeriv hb hT β lam γ V₂‖ ≤
      tikhonovGradLipConst hb hT β lam γ M * ‖V₁ - V₂‖ := by
  have hM : 0 ≤ M := (norm_nonneg V₁).trans hV₁
  have hC := (c2EmbedConst_pos hb hT).le
  let C := c2EmbedConst hb hT; let W := Real.exp (2 * lam * (b + |β| * Ttilde))
  let K₀ := (3 * C + 8 * C ^ 2 * M) ^ 2 + 8 * C ^ 2 * (3 * C + 4 * C ^ 2 * M) * M
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (tikhonovGradLipConst_pos_of_nonneg hb hT β lam hγ hM).le (norm_nonneg _))
    fun h ↦ ?_
  have hint1 := integrableOn_nonlinear_mul_linearized hb hT β lam V₁ h
  have hint2 := integrableOn_nonlinear_mul_linearized hb hT β lam V₂ h
  have hsub_i := (integral_sub hint1 hint2).symm.trans
    (setIntegral_congr_fun (rectOpens b Ttilde).isOpen.measurableSet fun x _ ↦
      show nonlinearDiffOp hb hT V₁ x * linearizedDiffOp hb hT V₁ h x * carlemanWeight β lam x -
          nonlinearDiffOp hb hT V₂ x * linearizedDiffOp hb hT V₂ h x * carlemanWeight β lam x =
        (nonlinearDiffOp hb hT V₁ x * linearizedDiffOp hb hT V₁ h x -
          nonlinearDiffOp hb hT V₂ x * linearizedDiffOp hb hT V₂ h x) * carlemanWeight β lam x
      by ring)
  rw [sub_apply, tikhonovFDeriv_apply, tikhonovFDeriv_apply,
    show ∀ a b₁ c d : ℝ, (2 * a + 2 * γ * b₁) - (2 * c + 2 * γ * d) =
      2 * (a - c) + 2 * γ * (b₁ - d) by intros; ring, hsub_i, ← inner_sub_left]
  have hint_norm : ‖∫ x in (rectOpens b Ttilde : Set Plane2),
        (nonlinearDiffOp hb hT V₁ x * linearizedDiffOp hb hT V₁ h x -
          nonlinearDiffOp hb hT V₂ x * linearizedDiffOp hb hT V₂ h x) * carlemanWeight β lam x‖ ≤
      (K₀ * ‖V₁ - V₂‖ * ‖h‖ * W) * (b * Ttilde) := by
    rw [← volume_real_rectOpens hb hT]
    refine norm_setIntegral_le_of_norm_le_const (isBounded_rectOpens b Ttilde).measure_lt_top
      fun x hx ↦ ?_
    have hsplit : nonlinearDiffOp hb hT V₁ x * linearizedDiffOp hb hT V₁ h x -
        nonlinearDiffOp hb hT V₂ x * linearizedDiffOp hb hT V₂ h x =
      (nonlinearDiffOp hb hT V₁ x - nonlinearDiffOp hb hT V₂ x) * linearizedDiffOp hb hT V₁ h x +
        nonlinearDiffOp hb hT V₂ x *
          (linearizedDiffOp hb hT V₁ h x - linearizedDiffOp hb hT V₂ h x) := by ring
    have hdS := abs_nonlinearDiffOp_sub_le hb hT hV₁ hV₂ x
    have hL1 : |linearizedDiffOp hb hT V₁ h x| ≤ (3 * C + 8 * C ^ 2 * M) * ‖h‖ :=
      (abs_linearizedDiffOp_le hb hT V₁ h x).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; nlinarith) (norm_nonneg h))
    have hS2 := abs_nonlinearDiffOp_le_of_norm_le hb hT hV₂ x
    have hdL := abs_linearizedDiffOp_sub_left_le hb hT V₁ V₂ h x
    have hp1 : |(nonlinearDiffOp hb hT V₁ x - nonlinearDiffOp hb hT V₂ x) *
          linearizedDiffOp hb hT V₁ h x| ≤ (3 * C + 8 * C ^ 2 * M) ^ 2 * ‖V₁ - V₂‖ * ‖h‖ := by
      rw [abs_mul]
      exact (mul_le_mul hdS hL1 (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [C]; ring)
    have hp2 : |nonlinearDiffOp hb hT V₂ x *
          (linearizedDiffOp hb hT V₁ h x - linearizedDiffOp hb hT V₂ h x)| ≤
        8 * C ^ 2 * (3 * C + 4 * C ^ 2 * M) * M * ‖V₁ - V₂‖ * ‖h‖ := by
      rw [abs_mul]
      exact (mul_le_mul hS2 hdL (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [C]; ring)
    have hcomb : |nonlinearDiffOp hb hT V₁ x * linearizedDiffOp hb hT V₁ h x -
          nonlinearDiffOp hb hT V₂ x * linearizedDiffOp hb hT V₂ h x| ≤
        K₀ * ‖V₁ - V₂‖ * ‖h‖ := by
      rw [hsplit]
      exact ((abs_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by dsimp only [K₀]; ring)
    have hw : carlemanWeight β lam x ≤ W := by
      simpa [W, abs_of_nonneg hlam] using
        carlemanWeight_le_exp_on_closure hb hT β lam (subset_closure hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (carlemanWeight_pos β lam x)]
    exact mul_le_mul hcomb hw (carlemanWeight_pos β lam x).le (by positivity)
  have h2int : ‖2 * ∫ x in (rectOpens b Ttilde : Set Plane2),
        (nonlinearDiffOp hb hT V₁ x * linearizedDiffOp hb hT V₁ h x -
          nonlinearDiffOp hb hT V₂ x * linearizedDiffOp hb hT V₂ h x) * carlemanWeight β lam x‖ ≤
      2 * ((K₀ * ‖V₁ - V₂‖ * ‖h‖ * W) * (b * Ttilde)) := by
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hint_norm (by norm_num)
  have h2inn : ‖2 * γ * ⟪V₁ - V₂, h⟫_ℝ‖ ≤ 2 * γ * (‖V₁ - V₂‖ * ‖h‖) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (V₁ - V₂) h)
      (mul_nonneg (by norm_num) hγ)
  refine (norm_add_le _ _).trans ((add_le_add h2int h2inn).trans_eq ?_)
  rw [tikhonovGradLipConst_def]; dsimp only [K₀, W, C]; ring

/-- Explicit Lipschitz bound for `tikhonovGrad` on `{V | ‖V‖ ≤ M}` when `0 ≤ lam` and `0 ≤ γ`. -/
theorem norm_tikhonovGrad_sub_le_of_norm_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β : ℝ) {lam γ M : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    {V₁ V₂ : rectH(b, Ttilde, 4)} (hV₁ : ‖V₁‖ ≤ M) (hV₂ : ‖V₂‖ ≤ M) :
    ‖tikhonovGrad hb hT β lam γ V₁ - tikhonovGrad hb hT β lam γ V₂‖ ≤
      tikhonovGradLipConst hb hT β lam γ M * ‖V₁ - V₂‖ :=
  (norm_tikhonovGrad_sub_le_fderiv hb hT β lam γ V₁ V₂).trans
    (norm_tikhonovFDeriv_sub_le_of_norm_le hb hT β hlam hγ hV₁ hV₂)

/-- Explicit Lipschitz bound for `tikhonovFDeriv` on `admClosedBall hb hT M q₀ q₁`. -/
theorem norm_tikhonovFDeriv_sub_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β : ℝ) {lam γ M : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) {q₀ q₁ : edgeLp(Ttilde)}
    {V₁ V₂ : rectH(b, Ttilde, 4)} (hV₁ : V₁ ∈ admClosedBall hb hT M q₀ q₁)
    (hV₂ : V₂ ∈ admClosedBall hb hT M q₀ q₁) :
    ‖tikhonovFDeriv hb hT β lam γ V₁ - tikhonovFDeriv hb hT β lam γ V₂‖ ≤
      tikhonovGradLipConst hb hT β lam γ M * ‖V₁ - V₂‖ :=
  norm_tikhonovFDeriv_sub_le_of_norm_le hb hT β hlam hγ
    ((mem_admClosedBall_iff hb hT M q₀ q₁).1 hV₁).2.2.2
    ((mem_admClosedBall_iff hb hT M q₀ q₁).1 hV₂).2.2.2

/-- Explicit Lipschitz bound for `tikhonovGrad` on `admClosedBall hb hT M q₀ q₁`. -/
theorem norm_tikhonovGrad_sub_le {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β : ℝ) {lam γ M : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) {q₀ q₁ : edgeLp(Ttilde)}
    {V₁ V₂ : rectH(b, Ttilde, 4)} (hV₁ : V₁ ∈ admClosedBall hb hT M q₀ q₁)
    (hV₂ : V₂ ∈ admClosedBall hb hT M q₀ q₁) :
    ‖tikhonovGrad hb hT β lam γ V₁ - tikhonovGrad hb hT β lam γ V₂‖ ≤
      tikhonovGradLipConst hb hT β lam γ M * ‖V₁ - V₂‖ :=
  (norm_tikhonovGrad_sub_le_fderiv hb hT β lam γ V₁ V₂).trans
    (norm_tikhonovFDeriv_sub_le hb hT β hlam hγ hV₁ hV₂)

/-- **Theorem 4.5 (``, Lipschitz continuity of `J'_{λ, γ}`)**: Lipschitz continuity of
the Riesz gradient `tikhonovGrad` and Fréchet derivative `tikhonovFDeriv` on
`admClosedBall hb hT M q₀ q₁` with positive constant depending only on `(b, Ttilde, β, lam, γ, M)`
when `0 < lam`, `0 < γ`, and `0 < M`. -/
theorem tikhonovGrad_lipschitzOn_admClosedBall {b Ttilde : ℝ} (hb : 0 < b) (hT : 0 < Ttilde)
    (β : ℝ) {lam γ M : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hM : 0 < M) :
    ∃ Ctilde > 0, ∀ (q₀ q₁ : edgeLp(Ttilde)) {V₁ V₂ : rectH(b, Ttilde, 4)},
      V₁ ∈ admClosedBall hb hT M q₀ q₁ → V₂ ∈ admClosedBall hb hT M q₀ q₁ →
        ‖tikhonovGrad hb hT β lam γ V₁ - tikhonovGrad hb hT β lam γ V₂‖ ≤ Ctilde * ‖V₁ - V₂‖ ∧
          ‖tikhonovFDeriv hb hT β lam γ V₁ - tikhonovFDeriv hb hT β lam γ V₂‖ ≤
            Ctilde * ‖V₁ - V₂‖ :=
  ⟨tikhonovGradLipConst hb hT β lam γ M, tikhonovGradLipConst_pos hb hT β lam hγ hM,
    fun _ _ _ _ hV₁ hV₂ ↦ ⟨norm_tikhonovGrad_sub_le hb hT β hlam.le hγ.le hV₁ hV₂,
      norm_tikhonovFDeriv_sub_le hb hT β hlam.le hγ.le hV₁ hV₂⟩⟩

end Papers.arxiv_2103_10431
