module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik M. Bollt, Shane D. Ross, "Is the
   Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?", arXiv:2109.12163 (v1),
   https://arxiv.org/abs/2109.12163, DOI: https://doi.org/10.3390/math9212731. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2109_12163.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Dimensional Nonlinear Saddle Flow (Section 5 and Appendix A)

Formalization of Section 5 (equations (26)--(33)) and Appendix A of Bollt and Ross (*Is the
Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?*, `arXiv:2109.12163v1`), on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Invariant phase domain `M = {(x, y) : |y| < 1}` (`saddleDomain`), punctured invariant domain
  `M_+ = {(x, y) ∈ M : y ≠ 0}` (`saddlePuncturedDomain`), cubic saddle vector field
  `saddleField`, explicit flow `saddleFlow`, ODE and cocycle verification, and `saddleSubtypeFlow`.
- Spatial Jacobian, right Cauchy--Green tensor `flowCauchyGreen saddleFlow`, exact backward-time
  FTLE equivalence `((1 - y^2) e^{2t} + y^2)^3 ≤ e^{2t}`, `O(t)` expansion to `1 - 3y^2` on
  `y^2 < 2/3`, and sharp breakdown counterexample on `2/3 < y^2 < 1` at `(0, 9/10)`.
- Eulerian strain tensor `diag(1, -1 + 3y^2)`, sharp `min`/`max` attraction and repulsion rates,
  and proof that neither `-1 + 3y^2` nor `attractionRate saddleField` is a Koopman eigenfunction.
- Appendix A Koopman eigenfunctions `saddleKEIGReal` and `saddleKEIGComplex`: direct partial
  derivative and Koopman PDE verification on `M_+`, exact flow equivariance for arbitrary `h`,
  constant `-1` eigenfunction at `λ = 0`, and uncountably many unit-normalized pairwise
  non-proportional eigenfunctions for every `λ ∈ ℂ`.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2109_12163

/-! ### 1. Domains, Vector Field, Explicit Flow, and Group Laws -/

section FlowAndDomain

/-- Open invariant strip `M = {(x, y) ∈ ℝ² | |y| < 1}` for the nonlinear saddle system. -/
def saddleDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 1| < 1}

theorem saddleDomain_def :
    saddleDomain = {p : EuclideanSpace ℝ (Fin 2) | |p 1| < 1} := by rfl

@[simp]
theorem mem_saddleDomain_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ saddleDomain ↔ |p 1| < 1 := Iff.rfl

theorem isOpen_saddleDomain : IsOpen saddleDomain :=
  isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.abs continuous_const

theorem sq_lt_one_of_mem_saddleDomain {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) :
    p 1 ^ 2 < 1 := by
  have hab : |p 1| < 1 := hp
  nlinarith [sq_abs (p 1), abs_nonneg (p 1)]

theorem one_sub_sq_pos_of_mem_saddleDomain {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) :
    0 < 1 - p 1 ^ 2 :=
  sub_pos.mpr (sq_lt_one_of_mem_saddleDomain hp)

/-- Open invariant punctured domain `M_+ = {(x, y) ∈ M | y ≠ 0}` for the saddle KEIG formula. -/
def saddlePuncturedDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 1| < 1 ∧ p 1 ≠ 0}

theorem saddlePuncturedDomain_def :
    saddlePuncturedDomain = {p : EuclideanSpace ℝ (Fin 2) | |p 1| < 1 ∧ p 1 ≠ 0} := by rfl

@[simp]
theorem mem_saddlePuncturedDomain_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ saddlePuncturedDomain ↔ |p 1| < 1 ∧ p 1 ≠ 0 := Iff.rfl

theorem saddlePuncturedDomain_subset : saddlePuncturedDomain ⊆ saddleDomain :=
  fun _ hp ↦ hp.1

theorem isOpen_saddlePuncturedDomain : IsOpen saddlePuncturedDomain :=
  isOpen_saddleDomain.inter
    (isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).isOpen_compl

/-- Nonlinear saddle vector field `v(x, y) = (x, -y + y^3)`. -/
def saddleField (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarVec2 (p 0) (-p 1 + p 1 ^ 3)

theorem saddleField_def :
    saddleField = fun p : EuclideanSpace ℝ (Fin 2) ↦ planarVec2 (p 0) (-p 1 + p 1 ^ 3) := by rfl

theorem saddleField_apply (p : EuclideanSpace ℝ (Fin 2)) :
    saddleField p = planarVec2 (p 0) (-p 1 + p 1 ^ 3) := by rfl

@[simp]
theorem saddleField_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    saddleField p 0 = p 0 := by simp [saddleField_def]

@[simp]
theorem saddleField_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    saddleField p 1 = -p 1 + p 1 ^ 3 := by simp [saddleField_def]

private lemma matrix_of_diag_eq_diagonal (a b : ℝ) :
    Matrix.of ![![a, 0], ![0, b]] = Matrix.diagonal ![a, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma hasDerivAt_exp_two (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * t)) t := by
  have h := ((hasDerivAt_id t).const_mul 2).exp
  refine h.congr_deriv ?_
  simp only [id_eq, mul_one]; ring

private lemma hasDerivAt_planarVec2 {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ planarVec2 (f τ) (g τ)) (planarVec2 df dg) t := by
  have heq : (fun τ ↦ planarVec2 (f τ) (g τ)) =
      fun τ ↦ f τ • planarVec2 1 0 + g τ • planarVec2 0 1 := by
    ext τ i
    fin_cases i <;> simp
  have hgoal : df • planarVec2 1 0 + dg • planarVec2 0 1 = planarVec2 df dg := by
    apply planarVec2_ext <;> simp
  rw [heq, ← hgoal]
  exact (hf.smul_const (planarVec2 1 0)).fun_add (hg.smul_const (planarVec2 0 1))

/-- Total Fréchet derivative of `saddleField` at any planar point `p`. -/
theorem hasFDerivAt_saddleField (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt saddleField
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, -1 + 3 * p 1 ^ 2])) p := by
  rw [← matrix_of_diag_eq_diagonal]
  refine hasFDerivAt_fin_two_of_partials ?_ ?_
  · have hproj0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
        (EuclideanSpace.proj (𝕜 := ℝ) 0) p := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
        ((1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
      simpa only [one_smul, zero_smul, add_zero] using hproj0
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ saddleField_apply_zero q)
  · have h1 : HasDerivAt (fun y : ℝ ↦ -y + y ^ 3) (-1 + 3 * p 1 ^ 2) (p 1) := by
      have hy := (hasDerivAt_id (p 1)).neg.fun_add (hasDerivAt_pow 3 (p 1))
      refine hy.congr_deriv ?_
      ring
    have hproj1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
        (EuclideanSpace.proj (𝕜 := ℝ) 1) p := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
    have hc := h1.comp_hasFDerivAt p hproj1
    refine (hc.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ saddleField_apply_one q)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]

theorem differentiableAt_saddleField (p : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ saddleField p :=
  (hasFDerivAt_saddleField p).differentiableAt

/-- Explicit flow map `F_t(x, y) = (x e^t, y / √((1 - y^2) e^{2t} + y^2))`. -/
noncomputable def saddleFlow (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarVec2 (p 0 * Real.exp t)
    (p 1 / Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2))

theorem saddleFlow_def :
    saddleFlow = fun t p ↦ planarVec2 (p 0 * Real.exp t)
      (p 1 / Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2)) := by rfl

theorem saddleFlow_apply (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    saddleFlow t p = planarVec2 (p 0 * Real.exp t)
      (p 1 / Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2)) := by rfl

@[simp]
theorem saddleFlow_apply_zero (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    saddleFlow t p 0 = p 0 * Real.exp t := by simp [saddleFlow_def]

@[simp]
theorem saddleFlow_apply_one (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    saddleFlow t p 1 = p 1 / Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) := by
  simp [saddleFlow_def]

/-- Positivity of the flow denominator `(1 - y^2) e^{2t} + y^2` for `|y| < 1` and all `t ∈ ℝ`. -/
theorem saddleDenom_pos {y : ℝ} (hy : |y| < 1) (t : ℝ) :
    0 < (1 - y ^ 2) * Real.exp (2 * t) + y ^ 2 := by
  have hy2 : y ^ 2 < 1 := by nlinarith [sq_abs y, abs_nonneg y]
  have h1 : 0 < (1 - y ^ 2) * Real.exp (2 * t) :=
    mul_pos (sub_pos.mpr hy2) (Real.exp_pos (2 * t))
  linarith [sq_nonneg y]

private lemma one_sub_saddleFlow_sq {y : ℝ} (hy : |y| < 1) (t : ℝ) :
    1 - (y / Real.sqrt ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2)) ^ 2 =
      (1 - y ^ 2) * Real.exp (2 * t) / ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) := by
  have hD : 0 < (1 - y ^ 2) * Real.exp (2 * t) + y ^ 2 := saddleDenom_pos hy t
  rw [div_pow, Real.sq_sqrt hD.le]
  field_simp [hD.ne']
  ring

/-- Global invariance of `saddleDomain` under `saddleFlow` for all `t ∈ ℝ`. -/
theorem saddleFlow_mem_saddleDomain {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain)
    (t : ℝ) : saddleFlow t p ∈ saddleDomain := by
  rw [mem_saddleDomain_iff, saddleFlow_apply_one]
  have hD := saddleDenom_pos hp t
  have hpos : 0 < 1 - (p 1 / Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2)) ^ 2 := by
    rw [one_sub_saddleFlow_sq hp t]
    exact div_pos (mul_pos (one_sub_sq_pos_of_mem_saddleDomain hp) (Real.exp_pos (2 * t))) hD
  have hsq : (p 1 / Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2)) ^ 2 < 1 :=
    sub_pos.mp hpos
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (p 1 / Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2))]

/-- Global invariance of `saddlePuncturedDomain` under `saddleFlow` for all `t ∈ ℝ`. -/
theorem saddleFlow_mem_saddlePuncturedDomain {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (t : ℝ) : saddleFlow t p ∈ saddlePuncturedDomain := by
  refine ⟨saddleFlow_mem_saddleDomain hp.1 t, ?_⟩
  rw [saddleFlow_apply_one]
  exact div_ne_zero hp.2 (Real.sqrt_pos.mpr (saddleDenom_pos hp.1 t)).ne'

@[simp]
theorem saddleFlow_zero (p : EuclideanSpace ℝ (Fin 2)) : saddleFlow 0 p = p := by
  apply planarVec2_ext <;> simp

/-- One-parameter flow cocycle identity `saddleFlow (s + t) p = saddleFlow s (saddleFlow t p)`
on `saddleDomain`. -/
theorem saddleFlow_add {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) (s t : ℝ) :
    saddleFlow (s + t) p = saddleFlow s (saddleFlow t p) := by
  apply planarVec2_ext
  · simp only [saddleFlow_apply_zero, Real.exp_add]; ring
  · simp only [saddleFlow_apply_one]
    set y : ℝ := p 1
    set D_t : ℝ := (1 - y ^ 2) * Real.exp (2 * t) + y ^ 2
    set D_st : ℝ := (1 - y ^ 2) * Real.exp (2 * (s + t)) + y ^ 2
    have hDt : 0 < D_t := saddleDenom_pos hp t
    have hDst : 0 < D_st := saddleDenom_pos hp (s + t)
    have hD_inner : (1 - (y / Real.sqrt D_t) ^ 2) * Real.exp (2 * s) +
        (y / Real.sqrt D_t) ^ 2 = D_st / D_t := by
      rw [div_pow, Real.sq_sqrt hDt.le]
      have hexp : Real.exp (2 * (s + t)) = Real.exp (2 * s) * Real.exp (2 * t) := by
        rw [mul_add, Real.exp_add]
      field_simp [hDt.ne']
      dsimp only [D_st, D_t]
      rw [hexp]; ring
    rw [hD_inner, Real.sqrt_div hDst.le, div_div_div_cancel_right₀
      (Real.sqrt_pos.mpr hDt).ne']

/-- `t ↦ saddleFlow t p` solves the autonomous ODE `x' = saddleField x` for `p ∈ saddleDomain`. -/
theorem hasDerivAt_saddleFlow {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) (t : ℝ) :
    HasDerivAt (fun τ ↦ saddleFlow τ p) (saddleField (saddleFlow t p)) t := by
  have hx : HasDerivAt (fun τ : ℝ ↦ p 0 * Real.exp τ) (saddleField (saddleFlow t p) 0) t := by
    rw [saddleField_apply_zero, saddleFlow_apply_zero]
    simpa only [mul_comm] using (Real.hasDerivAt_exp t).const_mul (p 0)
  have hD_pos : 0 < (1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2 := saddleDenom_pos hp t
  have hD_deriv : HasDerivAt (fun τ : ℝ ↦ (1 - p 1 ^ 2) * Real.exp (2 * τ) + p 1 ^ 2)
      ((1 - p 1 ^ 2) * (2 * Real.exp (2 * t))) t :=
    ((hasDerivAt_exp_two t).const_mul (1 - p 1 ^ 2)).add_const (p 1 ^ 2)
  have hsqrt := hD_deriv.sqrt hD_pos.ne'
  have hy_div := (hasDerivAt_const t (p 1)).fun_div hsqrt (Real.sqrt_pos.mpr hD_pos).ne'
  have hy_eq : (0 * Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) -
        p 1 * ((1 - p 1 ^ 2) * (2 * Real.exp (2 * t)) /
          (2 * Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2)))) /
        Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 2 =
      saddleField (saddleFlow t p) 1 := by
    simp only [saddleField_apply_one, saddleFlow_apply_one]
    have hsq := Real.sq_sqrt hD_pos.le
    set sD := Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2)
    field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
    rw [hsq]; ring
  have hy := hy_div.congr_deriv hy_eq
  have hvec : (fun τ ↦ saddleFlow τ p) =
      fun τ ↦ planarVec2 (p 0 * Real.exp τ)
        (p 1 / Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * τ) + p 1 ^ 2)) := rfl
  rw [hvec, ← planarVec2_eta (saddleField (saddleFlow t p))]
  exact hasDerivAt_planarVec2 hx hy

theorem hasOrbitOn_saddleFlow {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) :
    HasOrbitOn saddleField saddleDomain univ (fun t ↦ saddleFlow t p) :=
  hasOrbitOn_iff.mpr fun t _ ↦ ⟨saddleFlow_mem_saddleDomain hp t, hasDerivAt_saddleFlow hp t⟩

theorem hasOrbitOn_saddleFlow_punctured {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) :
    HasOrbitOn saddleField saddlePuncturedDomain univ (fun t ↦ saddleFlow t p) :=
  hasOrbitOn_iff.mpr fun t _ ↦
    ⟨saddleFlow_mem_saddlePuncturedDomain hp t, hasDerivAt_saddleFlow hp.1 t⟩

private lemma continuous_saddleFlow_subtype :
    Continuous (Function.uncurry fun t (p : saddleDomain) ↦
      (⟨saddleFlow t p.1, saddleFlow_mem_saddleDomain p.2 t⟩ : saddleDomain)) := by
  refine Continuous.subtype_mk ?_ _
  have hp1 : Continuous fun q : ℝ × saddleDomain ↦ q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h0 : Continuous fun q : ℝ × saddleDomain ↦ q.2.1 0 * Real.exp q.1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hp1).mul
      (Real.continuous_exp.comp continuous_fst)
  have h1y : Continuous fun q : ℝ × saddleDomain ↦ q.2.1 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hp1
  have hD : Continuous fun q : ℝ × saddleDomain ↦
      (1 - q.2.1 1 ^ 2) * Real.exp (2 * q.1) + q.2.1 1 ^ 2 :=
    ((continuous_const.sub (h1y.pow 2)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).add (h1y.pow 2)
  have h1 : Continuous fun q : ℝ × saddleDomain ↦
      q.2.1 1 / Real.sqrt ((1 - q.2.1 1 ^ 2) * Real.exp (2 * q.1) + q.2.1 1 ^ 2) :=
    h1y.div hD.sqrt fun q ↦ (Real.sqrt_pos.mpr (saddleDenom_pos q.2.2 q.1)).ne'
  have hsum :=
    (h0.smul (continuous_const : Continuous fun _ : ℝ × saddleDomain ↦ planarVec2 1 0)).add
      (h1.smul (continuous_const : Continuous fun _ : ℝ × saddleDomain ↦ planarVec2 0 1))
  refine hsum.congr fun q ↦ ?_
  apply planarVec2_ext <;> simp [saddleFlow_def]

/-- Bundled global continuous-time flow `Flow ℝ saddleDomain` for the nonlinear saddle system. -/
noncomputable def saddleSubtypeFlow : Flow ℝ saddleDomain where
  toFun t p := ⟨saddleFlow t p.1, saddleFlow_mem_saddleDomain p.2 t⟩
  cont' := continuous_saddleFlow_subtype
  map_add' s t p := Subtype.ext (saddleFlow_add p.2 s t)
  map_zero' p := Subtype.ext (saddleFlow_zero p.1)

theorem saddleSubtypeFlow_def (t : ℝ) (p : saddleDomain) :
    saddleSubtypeFlow t p = ⟨saddleFlow t p.1, saddleFlow_mem_saddleDomain p.2 t⟩ := by rfl

@[simp]
theorem saddleSubtypeFlow_apply (t : ℝ) (p : saddleDomain) :
    (saddleSubtypeFlow t p : EuclideanSpace ℝ (Fin 2)) = saddleFlow t p.1 := by rfl

end FlowAndDomain

/-! ### 2. Spatial Jacobian, Cauchy--Green Tensor, and Backward-Time FTLE -/

section CauchyGreenAndFTLE

/-- Total spatial Fréchet derivative of `saddleFlow t` on `saddleDomain`. -/
theorem hasFDerivAt_saddleFlow (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) :
    HasFDerivAt (saddleFlow t)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![Real.exp t,
        Real.exp (2 * t) / (((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
          Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2))])) p := by
  rw [← matrix_of_diag_eq_diagonal]
  refine hasFDerivAt_fin_two_of_partials ?_ ?_
  · have hproj0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
        (EuclideanSpace.proj (𝕜 := ℝ) 0) p := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    have h0' : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 * Real.exp t)
        (Real.exp t • EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
      (hproj0.const_mul (Real.exp t)).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ mul_comm (q 0) (Real.exp t))
    have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 * Real.exp t)
        (Real.exp t • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
      simpa only [zero_smul, add_zero] using h0'
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ saddleFlow_apply_zero t q)
  · set y : ℝ := p 1
    set D : ℝ := (1 - y ^ 2) * Real.exp (2 * t) + y ^ 2
    have hD : 0 < D := saddleDenom_pos hp t
    have hz2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y :=
      (hasDerivAt_pow 2 y).congr_deriv (by norm_num)
    have hd : HasDerivAt (fun z : ℝ ↦ (1 - z ^ 2) * Real.exp (2 * t) + z ^ 2)
        ((-2 * y) * Real.exp (2 * t) + 2 * y) y := by
      have h1 := (((hasDerivAt_const y (1 : ℝ)).fun_sub hz2).mul_const (Real.exp (2 * t)))
      exact (h1.fun_add hz2).congr_deriv (by ring)
    have hdiv := (hasDerivAt_id y).fun_div (hd.sqrt hD.ne') (Real.sqrt_pos.mpr hD).ne'
    have hderiv_eq : (1 * Real.sqrt D - y * (((-2 * y) * Real.exp (2 * t) + 2 * y) /
          (2 * Real.sqrt D))) / (Real.sqrt D) ^ 2 =
        Real.exp (2 * t) / (D * Real.sqrt D) := by
      have hsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD.le
      field_simp [(Real.sqrt_pos.mpr hD).ne']
      rw [hsq]; dsimp only [D]; ring
    have hproj1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
        (EuclideanSpace.proj (𝕜 := ℝ) 1) p := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
    have hcomp := (hdiv.congr_deriv hderiv_eq).comp_hasFDerivAt p hproj1
    refine (hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ saddleFlow_apply_one t q)).congr_fderiv ?_
    ext v; simp [smul_eq_mul, mul_comm]

/-- Spatial deformation matrix `∇ F_t(p)` on `saddleDomain`. -/
theorem deformationMatrix_saddleFlow (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) :
    Matrix.deformationMatrix (saddleFlow t) p =
      Matrix.diagonal ![Real.exp t,
        Real.exp (2 * t) / (((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
          Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2))] :=
  Matrix.deformationMatrix_eq_of_hasFDerivAt (hasFDerivAt_saddleFlow t hp)

/-- Right Cauchy--Green deformation tensor `C_t(p)` of the nonlinear saddle flow (Eq. (28)). -/
theorem flowCauchyGreen_saddleFlow (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) :
    flowCauchyGreen saddleFlow t p =
      Matrix.diagonal ![Real.exp (2 * t),
        Real.exp (4 * t) / ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3] := by
  rw [flowCauchyGreen_def, deformationMatrix_saddleFlow t hp, Matrix.rightCauchyGreen_def,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  have hD : 0 < (1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2 := saddleDenom_pos hp t
  have h00 : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add, two_mul]
  have h11 : (Real.exp (2 * t) / (((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
        Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2))) *
      (Real.exp (2 * t) / (((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
        Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2))) =
      Real.exp (4 * t) / ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3 := by
    rw [div_mul_div_comm, ← Real.exp_add]
    have h4 : 2 * t + 2 * t = 4 * t := by ring
    have hsq : Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
        Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) =
        (1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2 := Real.mul_self_sqrt hD.le
    have hden : (((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
          Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2)) *
        (((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
          Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2)) =
        ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3 := by
      linear_combination ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 2 * hsq
    rw [h4, hden]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.diagonal_apply_eq]
    change Real.exp t * Real.exp t = Real.exp (2 * t)
    exact h00
  · simp
  · simp
  · simp only [Matrix.diagonal_apply_eq]
    change (Real.exp (2 * t) / (((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
        Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2))) *
      (Real.exp (2 * t) / (((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) *
        Real.sqrt ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2))) = _
    exact h11

private lemma maxEigenvalue_congr {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma maxEigenvalue_diagonal_fin_two (a b : ℝ) :
    (Matrix.isHermitian_iff_isSymm.mpr
      (by rw [Matrix.IsSymm, Matrix.diagonal_transpose] :
        (Matrix.diagonal ![a, b]).IsSymm)).maxEigenvalue = max a b := by
  have hS : (Matrix.diagonal ![a, b]).IsSymm := by rw [Matrix.IsSymm, Matrix.diagonal_transpose]
  rw [Matrix.IsSymm.maxEigenvalue_fin_two_entries hS]
  simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (a - b) ^ 2 + 4 * 0 ^ 2 = (a - b) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_or_gt a b with hab | hab
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
  · rw [max_eq_left hab.le, abs_of_pos (sub_pos.mpr hab)]; ring

/-- Exact maximum eigenvalue of `flowCauchyGreen saddleFlow t p` on `saddleDomain`. -/
theorem maxEigenvalue_flowCauchyGreen_saddleFlow (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) :
    (Matrix.posSemidef_rightCauchyGreen
      (Matrix.deformationMatrix (saddleFlow t) p)).isHermitian.maxEigenvalue =
      max (Real.exp (2 * t))
        (Real.exp (4 * t) / ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3) := by
  have hcg := flowCauchyGreen_saddleFlow t hp
  rw [flowCauchyGreen_def] at hcg
  have hS : (Matrix.diagonal ![Real.exp (2 * t),
      Real.exp (4 * t) / ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3]).IsSymm := by
    rw [Matrix.IsSymm, Matrix.diagonal_transpose]
  have heq := maxEigenvalue_congr hcg
    (Matrix.posSemidef_rightCauchyGreen (Matrix.deformationMatrix (saddleFlow t) p)).isHermitian
    (Matrix.isHermitian_iff_isSymm.mpr hS)
  exact heq.trans (maxEigenvalue_diagonal_fin_two _ _)

/-- Exact closed-form FTLE of `saddleFlow` on `saddleDomain`. -/
theorem flowFTLE_saddleFlow_eq (t : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) :
    flowFTLE saddleFlow t p =
      Real.log (max (Real.exp (2 * t))
        (Real.exp (4 * t) / ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3)) / (2 * |t|) := by
  have hpos : 0 ≤ (Matrix.posSemidef_rightCauchyGreen
      (Matrix.deformationMatrix (saddleFlow t) p)).isHermitian.maxEigenvalue := by
    rw [maxEigenvalue_flowCauchyGreen_saddleFlow t hp]
    exact le_max_of_le_left (Real.exp_pos (2 * t)).le
  rw [flowFTLE_eq_log_div hpos, maxEigenvalue_flowCauchyGreen_saddleFlow t hp]

/-- Exact equivalence for Eq. (29) (`nonlinear_saddle_FTLE`) at `t < 0`: the single-branch
formula holds if and only if `((1 - y^2) e^{2t} + y^2)^3 ≤ e^{2t}`. -/
theorem flowFTLE_saddleFlow_eq_backward_formula_iff {t : ℝ} (ht : t < 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) :
    flowFTLE saddleFlow t p = -(1 / (2 * t)) * Real.log
        (Real.exp (4 * t) / ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3) ↔
      ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3 ≤ Real.exp (2 * t) := by
  set D : ℝ := (1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2
  set α : ℝ := Real.exp (2 * t)
  set β : ℝ := Real.exp (4 * t) / D ^ 3
  have hD : 0 < D := saddleDenom_pos hp t
  have hα : 0 < α := Real.exp_pos (2 * t)
  have hβ : 0 < β := div_pos (Real.exp_pos (4 * t)) (pow_pos hD 3)
  have h4 : Real.exp (4 * t) = α * α := by
    dsimp only [α]; rw [← Real.exp_add]; congr 1; ring
  rw [flowFTLE_saddleFlow_eq t hp, abs_of_neg ht]
  have hdiv : ∀ r : ℝ, r / (2 * -t) = -(1 / (2 * t)) * r := fun r ↦ by field_simp [ht.ne]
  rw [hdiv]
  have hc : -(1 / (2 * t)) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero ht.ne))
  constructor
  · intro heq
    have hlog := mul_left_cancel₀ hc heq
    have hαβ : α ≤ β := max_eq_right_iff.mp (Real.log_injOn_pos (lt_max_of_lt_left hα) hβ hlog)
    have hmul : D ^ 3 * α ≤ α * α := by
      have := (le_div_iff₀ (pow_pos hD 3)).mp hαβ
      linarith [h4]
    exact le_of_mul_le_mul_right hmul hα
  · intro hle
    have hαβ : α ≤ β := (le_div_iff₀ (pow_pos hD 3)).mpr
      (by rw [h4]; exact mul_le_mul_of_nonneg_left hle hα.le)
    rw [max_eq_right hαβ]

private lemma tendsto_saddleDenom_cube_slope (y : ℝ) :
    Tendsto (fun t : ℝ ↦
        (Real.exp (2 * t) - ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3) / t)
      (𝓝[<] (0 : ℝ)) (𝓝 (6 * y ^ 2 - 4)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (2 * t) - ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3
  have hg0 : g 0 = 0 := by simp [g]
  have hDe := hasDerivAt_exp_two 0
  rw [mul_zero, Real.exp_zero, mul_one] at hDe
  have hD : HasDerivAt (fun t : ℝ ↦ (1 - y ^ 2) * Real.exp (2 * t) + y ^ 2)
      (2 * (1 - y ^ 2)) 0 :=
    ((hDe.const_mul (1 - y ^ 2)).add_const (y ^ 2)).congr_deriv (by ring)
  have hD3 : HasDerivAt (fun t : ℝ ↦ ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3)
      (6 * (1 - y ^ 2)) 0 := by
    refine (hD.pow 3).congr_deriv ?_
    simp only [mul_zero, Real.exp_zero, mul_one, sub_add_cancel, Nat.cast_ofNat, one_pow]; ring
  have hg_deriv : HasDerivAt g (6 * y ^ 2 - 4) 0 := (hDe.fun_sub hD3).congr_deriv (by ring)
  have hsl := hg_deriv.tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt (Set.mem_Iio.mp ht))
  refine hsl.congr fun t ↦ ?_
  simp only [zero_add, hg0, sub_zero, smul_eq_mul, inv_mul_eq_div, g]

/-- For `y^2 < 2/3`, eventually as `t → 0⁻` we have `((1 - y^2) e^{2t} + y^2)^3 < e^{2t}`. -/
theorem eventually_saddleDenom_cube_lt_exp {y : ℝ} (hy : y ^ 2 < 2 / 3) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3 < Real.exp (2 * t) := by
  have hneg := (tendsto_saddleDenom_cube_slope y).eventually
    (Iio_mem_nhds (by linarith : 6 * y ^ 2 - 4 < 0))
  filter_upwards [hneg, self_mem_nhdsWithin] with t hgt ht
  have ht0 : t < 0 := ht
  have hg_pos : 0 < Real.exp (2 * t) - ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3 := by
    by_contra hle
    have : (Real.exp (2 * t) - ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3) / t ≥ 0 :=
      div_nonneg_of_nonpos (not_lt.mp hle) ht0.le
    linarith
  exact sub_pos.mp hg_pos

/-- Eventually as `t → 0⁻`, Eq. (29) (`nonlinear_saddle_FTLE`) holds on `y^2 < 2/3`. -/
theorem eventually_flowFTLE_saddleFlow_eq_backward_formula {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) (hy : p 1 ^ 2 < 2 / 3) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ),
      flowFTLE saddleFlow t p = -(1 / (2 * t)) * Real.log
        (Real.exp (4 * t) / ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3) := by
  filter_upwards [eventually_saddleDenom_cube_lt_exp hy, self_mem_nhdsWithin] with t hlt ht
  exact (flowFTLE_saddleFlow_eq_backward_formula_iff ht hp).mpr hlt.le

private lemma abs_mem_uIcc_le {t u : ℝ} (hu : u ∈ uIcc (0 : ℝ) t) : |u| ≤ |t| := by
  rw [abs_le]
  exact ⟨(le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)).trans hu.1,
    hu.2.trans (max_le (abs_nonneg t) (le_abs_self t))⟩

private lemma abs_exp_two_sub_one_le {s : ℝ} (hs : |s| ≤ 1) :
    |Real.exp (2 * s) - 1| ≤ (2 * Real.exp 2) * |s| := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) s,
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * u)) (uIcc 0 s) u :=
    fun u _ ↦ (hasDerivAt_exp_two u).hasDerivWithinAt
  have hb : ∀ u ∈ uIcc (0 : ℝ) s, ‖2 * Real.exp (2 * u)‖ ≤ 2 * Real.exp 2 := fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hu1 : u ≤ 1 := hu.2.trans (max_le zero_le_one (abs_le.mp hs).2)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hmvt := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    left_mem_uIcc right_mem_uIcc
  simpa only [mul_zero, Real.exp_zero, sub_zero, Real.norm_eq_abs] using hmvt

/-- Backward-time FTLE asymptotic expansion Eq. (30): on `y^2 < 2/3`,
`σ_t(x, y) - (1 - 3 y^2) = O(t)` as `t → 0⁻`. -/
theorem isBigO_flowFTLE_saddleFlow_sub {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain)
    (hy : p 1 ^ 2 < 2 / 3) :
    (fun t ↦ flowFTLE saddleFlow t p - (1 - 3 * p 1 ^ 2)) =O[𝓝[<] (0 : ℝ)] (fun t ↦ t) := by
  set y : ℝ := p 1
  let D : ℝ → ℝ := fun t ↦ (1 - y ^ 2) * Real.exp (2 * t) + y ^ 2
  have hD_cont : Continuous D :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      continuous_const
  have hD0 : D 0 = 1 := by simp [D]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hD_cont.continuousAt.eventually
      (by rw [hD0]; exact Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  set δ₀ : ℝ := min δ 1
  set C : ℝ := 8 * (1 - y ^ 2) * y ^ 2 * Real.exp 2
  have h1y : 0 ≤ 1 - y ^ 2 := (one_sub_sq_pos_of_mem_saddleDomain hp).le
  have hlog_bound : ∀ t ∈ Metric.ball (0 : ℝ) δ₀,
      |Real.log (D t) - 2 * (1 - y ^ 2) * t| ≤ C * |t| ^ 2 := by
    intro t ht
    have ht_dist : |t| < δ₀ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    have hD_uIcc : ∀ u ∈ uIcc (0 : ℝ) t, (1 / 2 : ℝ) < D u := fun u hu ↦ by
      apply hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_mem_uIcc_le hu).trans_lt (ht_dist.trans_le (min_le_left δ 1))
    have hd : ∀ u ∈ uIcc (0 : ℝ) t,
        HasDerivWithinAt (fun x : ℝ ↦ Real.log (D x) - 2 * (1 - y ^ 2) * x)
          (2 * (1 - y ^ 2) * y ^ 2 * (Real.exp (2 * u) - 1) / D u) (uIcc 0 t) u := by
      intro u hu
      have hDu_pos : 0 < D u := lt_trans (by norm_num) (hD_uIcc u hu)
      have hDD : HasDerivAt D ((1 - y ^ 2) * (2 * Real.exp (2 * u))) u :=
        ((hasDerivAt_exp_two u).const_mul (1 - y ^ 2)).add_const (y ^ 2)
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * (1 - y ^ 2) * x) (2 * (1 - y ^ 2)) u :=
        ((hasDerivAt_const u (2 * (1 - y ^ 2))).fun_mul (hasDerivAt_id u)).congr_deriv
          (by simp)
      have hsub := (hDD.log hDu_pos.ne').fun_sub hlin
      refine (hsub.congr_deriv ?_).hasDerivWithinAt
      field_simp [hDu_pos.ne']
      dsimp only [D]; ring
    have hb : ∀ u ∈ uIcc (0 : ℝ) t,
        ‖2 * (1 - y ^ 2) * y ^ 2 * (Real.exp (2 * u) - 1) / D u‖ ≤ C * |t| := by
      intro u hu
      have hDu : (1 / 2 : ℝ) < D u := hD_uIcc u hu
      have hu_abs : |u| ≤ |t| := abs_mem_uIcc_le hu
      have hexp :=
        (abs_exp_two_sub_one_le (hu_abs.trans (ht_dist.le.trans (min_le_right δ 1)))).trans
          (mul_le_mul_of_nonneg_left hu_abs (by positivity))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans (by norm_num) hDu), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * (1 - y ^ 2) * y ^ 2)]
      calc 2 * (1 - y ^ 2) * y ^ 2 * |Real.exp (2 * u) - 1| / D u
          ≤ (2 * (1 - y ^ 2) * y ^ 2 * (2 * Real.exp 2 * |t|)) / (1 / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hexp (by positivity)) (by norm_num) hDu.le
        _ = C * |t| := by dsimp only [C]; ring
    have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      left_mem_uIcc right_mem_uIcc
    have hz0 : Real.log (D 0) - 2 * (1 - y ^ 2) * 0 = 0 := by simp [hD0]
    rw [hz0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    calc |Real.log (D t) - 2 * (1 - y ^ 2) * t| ≤ C * |t| * |t| := hmvt
      _ = C * |t| ^ 2 := by ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨(3 / 2 : ℝ) * C, ?_⟩
  have hball : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Metric.ball (0 : ℝ) δ₀ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min hδ_pos zero_lt_one))
  filter_upwards [eventually_flowFTLE_saddleFlow_eq_backward_formula hp hy, hball,
    self_mem_nhdsWithin] with t hftle htb ht
  have ht0 : t < 0 := ht
  have hDt : 0 < D t := saddleDenom_pos hp t
  have hrew : flowFTLE saddleFlow t p - (1 - 3 * y ^ 2) =
      (3 / 2 : ℝ) * (Real.log (D t) - 2 * (1 - y ^ 2) * t) / t := by
    rw [hftle, Real.log_div (Real.exp_pos (4 * t)).ne' (pow_pos hDt 3).ne',
      Real.log_exp, Real.log_pow]
    field_simp [ht0.ne]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hrew, abs_div, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hdiv_le : (3 / 2 : ℝ) * |Real.log (D t) - 2 * (1 - y ^ 2) * t| / |t| ≤
      (3 / 2 : ℝ) * (C * |t| ^ 2) / |t| :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog_bound t htb) (by positivity))
      (abs_nonneg t)
  have htabs : |t| ≠ 0 := (abs_pos.mpr ht0.ne).ne'
  calc (3 / 2 : ℝ) * |Real.log (D t) - 2 * (1 - y ^ 2) * t| / |t|
      ≤ (3 / 2 : ℝ) * (C * |t| ^ 2) / |t| := hdiv_le
    _ = (3 / 2 : ℝ) * C * |t| := by field_simp [htabs]

/-- Convergent limit `σ_t(x, y) → 1 - 3 y^2` as `t → 0⁻` whenever `y^2 < 2/3`. -/
theorem tendsto_flowFTLE_saddleFlow_left_of_sq_lt {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) (hy : p 1 ^ 2 < 2 / 3) :
    Tendsto (fun t ↦ flowFTLE saddleFlow t p) (𝓝[<] (0 : ℝ)) (𝓝 (1 - 3 * p 1 ^ 2)) := by
  have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (0 : ℝ)) (𝓝 (0 : ℝ)) := nhdsWithin_le_nhds
  have hadd := ((isBigO_flowFTLE_saddleFlow_sub hp hy).trans_tendsto ht0).add_const
    (1 - 3 * p 1 ^ 2)
  rw [zero_add] at hadd
  exact hadd.congr fun t ↦ by ring

/-- Breakdown regime (`2/3 < y^2 < 1`): eventually as `t → 0⁻`, `e^{2t} < D(t)^3`, so the
first eigenvalue `e^{2t}` dominates. -/
theorem eventually_exp_lt_saddleDenom_cube {y : ℝ} (hy1 : 2 / 3 < y ^ 2) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), Real.exp (2 * t) < ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3 := by
  have hpos := (tendsto_saddleDenom_cube_slope y).eventually
    (Ioi_mem_nhds (by linarith : (0 : ℝ) < 6 * y ^ 2 - 4))
  filter_upwards [hpos, self_mem_nhdsWithin] with t hgt ht
  have ht0 : t < 0 := ht
  have hg_neg : Real.exp (2 * t) - ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3 < 0 := by
    by_contra hge
    have : (Real.exp (2 * t) - ((1 - y ^ 2) * Real.exp (2 * t) + y ^ 2) ^ 3) / t ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) ht0.le
    linarith
  exact sub_neg.mp hg_neg

/-- On `2/3 < y^2 < 1`, the backward-time FTLE equals `-1` eventually as `t → 0⁻`. -/
theorem eventually_flowFTLE_saddleFlow_eq_neg_one {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) (hy : 2 / 3 < p 1 ^ 2) :
    ∀ᶠ t in 𝓝[<] (0 : ℝ), flowFTLE saddleFlow t p = -1 := by
  filter_upwards [eventually_exp_lt_saddleDenom_cube hy, self_mem_nhdsWithin] with t hlt ht
  have ht0 : t < 0 := ht
  have hD : 0 < (1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2 := saddleDenom_pos hp t
  have h4 : Real.exp (4 * t) = Real.exp (2 * t) * Real.exp (2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle : Real.exp (4 * t) / ((1 - p 1 ^ 2) * Real.exp (2 * t) + p 1 ^ 2) ^ 3 ≤
      Real.exp (2 * t) := by
    rw [div_le_iff₀ (pow_pos hD 3), h4]
    exact mul_le_mul_of_nonneg_left hlt.le (Real.exp_pos (2 * t)).le
  rw [flowFTLE_saddleFlow_eq t hp, max_eq_left hle, Real.log_exp, abs_of_neg ht0]
  field_simp [ht0.ne]

theorem tendsto_flowFTLE_saddleFlow_left_of_two_thirds_lt {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddleDomain) (hy : 2 / 3 < p 1 ^ 2) :
    Tendsto (fun t ↦ flowFTLE saddleFlow t p) (𝓝[<] (0 : ℝ)) (𝓝 (-1)) :=
  tendsto_const_nhds.congr'
    ((eventually_flowFTLE_saddleFlow_eq_neg_one hp hy).mono fun _ h ↦ h.symm)

/-- Explicit Erratum #2 counterexample at `p₀ = (0, 9/10) ∈ M`: Eq. (29) (`nonlinear_saddle_FTLE`)
fails eventually as `t → 0⁻`, and `flowFTLE saddleFlow t p₀ = -1 ≠ -143/100 = 1 - 3 y^2`. -/
theorem flowFTLE_saddleFlow_counterexample_nine_tenths :
    let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 0 (9 / 10)
    p₀ ∈ saddleDomain ∧ (2 / 3 : ℝ) < p₀ 1 ^ 2 ∧
      (∀ᶠ t in 𝓝[<] (0 : ℝ),
        flowFTLE saddleFlow t p₀ = -1 ∧
        flowFTLE saddleFlow t p₀ ≠ -(1 / (2 * t)) * Real.log
          (Real.exp (4 * t) / ((1 - p₀ 1 ^ 2) * Real.exp (2 * t) + p₀ 1 ^ 2) ^ 3)) ∧
      (1 - 3 * p₀ 1 ^ 2 : ℝ) = -143 / 100 ∧
      (1 - 3 * p₀ 1 ^ 2 : ℝ) ≠ -1 := by
  dsimp only
  set p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 0 (9 / 10)
  have hp₀ : p₀ ∈ saddleDomain := by rw [mem_saddleDomain_iff, planarVec2_one]; norm_num
  have hy : (2 / 3 : ℝ) < p₀ 1 ^ 2 := by rw [planarVec2_one]; norm_num
  refine ⟨hp₀, hy, ?_, by rw [planarVec2_one]; norm_num, by rw [planarVec2_one]; norm_num⟩
  filter_upwards [eventually_flowFTLE_saddleFlow_eq_neg_one hp₀ hy,
    eventually_exp_lt_saddleDenom_cube hy, self_mem_nhdsWithin] with t hneg hlt ht
  refine ⟨hneg, fun heq ↦ ?_⟩
  linarith [(flowFTLE_saddleFlow_eq_backward_formula_iff ht hp₀).mp heq]

end CauchyGreenAndFTLE

/-! ### 3. Eulerian Strain, Attraction Rate, and Non-KEIG Proof -/

section EulerianStrainAndNonKEIG

/-- Eulerian rate-of-strain tensor `S(p) = diag(1, -1 + 3 y^2)` (Eq. (31)). -/
theorem eulerianStrain_saddleField (p : EuclideanSpace ℝ (Fin 2)) :
    eulerianStrain saddleField p = Matrix.diagonal ![1, -1 + 3 * p 1 ^ 2] := by
  have hf := hasFDerivAt_saddleField p
  rw [← matrix_of_diag_eq_diagonal] at hf ⊢
  simpa only [add_zero, zero_div] using eulerianStrain_fin_two_of_hasFDerivAt hf

/-- Sharp attraction rate `s₁(p) = min 1 (-1 + 3 y^2)` of the nonlinear saddle vector field. -/
theorem attractionRate_saddleField (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate saddleField p = min 1 (-1 + 3 * p 1 ^ 2) := by
  have hf := hasFDerivAt_saddleField p
  rw [← matrix_of_diag_eq_diagonal] at hf
  exact attractionRate_fin_two_eq_min_of_zeroShear hf (by ring)

/-- Sharp repulsion rate `s₂(p) = max 1 (-1 + 3 y^2)` of the nonlinear saddle vector field. -/
theorem repulsionRate_saddleField (p : EuclideanSpace ℝ (Fin 2)) :
    repulsionRate saddleField p = max 1 (-1 + 3 * p 1 ^ 2) := by
  have hf := hasFDerivAt_saddleField p
  rw [← matrix_of_diag_eq_diagonal] at hf
  exact repulsionRate_fin_two_eq_max_of_zeroShear hf (by ring)

theorem attractionRate_saddleField_eq_of_sq_le {p : EuclideanSpace ℝ (Fin 2)}
    (hy : p 1 ^ 2 ≤ 2 / 3) : attractionRate saddleField p = -1 + 3 * p 1 ^ 2 := by
  rw [attractionRate_saddleField]; exact min_eq_right (by linarith)

theorem attractionRate_saddleField_eq_one_of_le_sq {p : EuclideanSpace ℝ (Fin 2)}
    (hy : 2 / 3 ≤ p 1 ^ 2) : attractionRate saddleField p = 1 := by
  rw [attractionRate_saddleField]; exact min_eq_left (by linarith)

/-- Counterexample to the paper's unrestricted claim `s₁(x, y) = -1 + 3 y^2` at `(0, 9/10)`. -/
theorem attractionRate_saddleField_counterexample_nine_tenths :
    let p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 0 (9 / 10)
    p₀ ∈ saddleDomain ∧ attractionRate saddleField p₀ = 1 ∧
      (-1 + 3 * p₀ 1 ^ 2 : ℝ) = 143 / 100 ∧
      attractionRate saddleField p₀ ≠ -1 + 3 * p₀ 1 ^ 2 := by
  dsimp only
  set p₀ : EuclideanSpace ℝ (Fin 2) := planarVec2 0 (9 / 10)
  have hp₀ : p₀ ∈ saddleDomain := by rw [mem_saddleDomain_iff, planarVec2_one]; norm_num
  have hs₁ : attractionRate saddleField p₀ = 1 :=
    attractionRate_saddleField_eq_one_of_le_sq (by rw [planarVec2_one]; norm_num)
  have hval : (-1 + 3 * p₀ 1 ^ 2 : ℝ) = 143 / 100 := by rw [planarVec2_one]; norm_num
  refine ⟨hp₀, hs₁, hval, ?_⟩
  rw [hs₁, hval]; norm_num

private lemma hasFDerivAt_saddleCandidate (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ -1 + 3 * q 1 ^ 2)
      (0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + (6 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hd : HasDerivAt (fun y : ℝ ↦ -1 + 3 * y ^ 2) (6 * p 1) (p 1) := by
    have h := (hasDerivAt_const (p 1) (-1 : ℝ)).fun_add
      ((hasDerivAt_pow 2 (p 1)).const_mul 3)
    exact h.congr_deriv (by ring)
  have hc := hd.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  refine hc.congr_fderiv ?_
  ext v; simp [smul_eq_mul]

/-- Action of the Koopman generator on the candidate `g(x, y) = -1 + 3 y^2` (Eq. (32)). -/
theorem koopmanGenOp_saddleField_candidate (p : EuclideanSpace ℝ (Fin 2)) :
    koopmanGenOp saddleField (fun q ↦ -1 + 3 * q 1 ^ 2) p =
      6 * p 1 ^ 2 * (-1 + 3 * p 1 ^ 2) - 12 * p 1 ^ 4 := by
  rw [koopmanGenOp_def, (hasFDerivAt_saddleCandidate p).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have h1 : (EuclideanSpace.proj (𝕜 := ℝ) 1) (saddleField p) = -p 1 + p 1 ^ 3 :=
    saddleField_apply_one p
  rw [h1]; ring

/-- The candidate `-1 + 3 y^2` is not a Koopman eigenfunction on `{y^2 < 2/3}` for any `λ ∈ ℂ`. -/
theorem not_isKoopmanPDE_saddle_candidate (lam : ℂ) :
    ¬ IsKoopmanPDE saddleField {p | p 1 ^ 2 < 2 / 3} lam
      (fun q ↦ ((-1 + 3 * q 1 ^ 2 : ℝ) : ℂ)) := by
  rw [isKoopmanPDE_iff]
  intro hpde
  have hp0 : planarVec2 0 0 ∈ {p : EuclideanSpace ℝ (Fin 2) | p 1 ^ 2 < 2 / 3} := by
    simp only [Set.mem_ofPred_eq, planarVec2_one]; norm_num
  have hp1 : planarVec2 0 (1 / 2) ∈ {p : EuclideanSpace ℝ (Fin 2) | p 1 ^ 2 < 2 / 3} := by
    simp only [Set.mem_ofPred_eq, planarVec2_one]; norm_num
  have hcomp : ∀ p, koopmanGenOp saddleField (fun q ↦ ((-1 + 3 * q 1 ^ 2 : ℝ) : ℂ)) p =
      ((koopmanGenOp saddleField (fun q ↦ -1 + 3 * q 1 ^ 2) p : ℝ) : ℂ) := fun p ↦ by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_saddleCandidate p)).fderiv
    change fderiv ℝ (fun q ↦ ((-1 + 3 * q 1 ^ 2 : ℝ) : ℂ)) p = _ at hd
    rw [koopmanGenOp_def, hd, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      koopmanGenOp_def, (hasFDerivAt_saddleCandidate p).fderiv]
  have h0 := hpde (planarVec2 0 0) hp0
  rw [hcomp, koopmanGenOp_saddleField_candidate, planarVec2_one] at h0
  have hlam : lam = 0 := by
    have h0' : (0 : ℂ) = lam * (-1 : ℂ) := by simpa using h0
    exact (mul_eq_zero.mp h0'.symm).resolve_right (by norm_num)
  have h1 := hpde (planarVec2 0 (1 / 2)) hp1
  rw [hcomp, koopmanGenOp_saddleField_candidate, hlam, zero_mul, planarVec2_one] at h1
  norm_num at h1

theorem not_isKoopmanPDE_saddle_candidate_real (lam : ℝ) :
    ¬ IsKoopmanPDE saddleField {p | p 1 ^ 2 < 2 / 3} lam (fun q ↦ -1 + 3 * q 1 ^ 2) := fun hpde ↦
  not_isKoopmanPDE_saddle_candidate (lam : ℂ)
    (isKoopmanPDE_ofReal hpde fun p _ ↦ (hasFDerivAt_saddleCandidate p).differentiableAt)

/-- The true attraction rate `attractionRate saddleField` is not a Koopman eigenfunction on
`{y^2 < 2/3}` for any `λ ∈ ℂ`. -/
theorem not_isKoopmanPDE_attractionRate_saddleField (lam : ℂ) :
    ¬ IsKoopmanPDE saddleField {p | p 1 ^ 2 < 2 / 3} lam
      (fun q ↦ (attractionRate saddleField q : ℂ)) := by
  rw [isKoopmanPDE_iff]
  intro hpde
  apply not_isKoopmanPDE_saddle_candidate lam
  rw [isKoopmanPDE_iff]
  intro p hp
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 1 ^ 2 < 2 / 3} :=
    isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).pow 2) continuous_const
  have heq : (fun q ↦ (attractionRate saddleField q : ℂ)) =ᶠ[𝓝 p]
      (fun q ↦ ((-1 + 3 * q 1 ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    rw [attractionRate_saddleField_eq_of_sq_le hq.le]
  have hpde_p := hpde p hp
  rw [koopmanGenOp_def, heq.fderiv_eq, ← koopmanGenOp_def] at hpde_p
  rw [hpde_p, attractionRate_saddleField_eq_of_sq_le hp.le]

theorem not_isKoopmanPDE_attractionRate_saddleField_domain (lam : ℂ) :
    ¬ IsKoopmanPDE saddleField saddleDomain lam
      (fun q ↦ (attractionRate saddleField q : ℂ)) := by
  rw [isKoopmanPDE_iff]
  intro hpde
  apply not_isKoopmanPDE_attractionRate_saddleField lam
  rw [isKoopmanPDE_iff]
  intro p hp
  refine hpde p ?_
  rw [mem_saddleDomain_iff, ← sq_lt_one_iff_abs_lt_one]
  have hsq : p 1 ^ 2 < 2 / 3 := hp
  linarith

theorem not_isKoopmanPDE_attractionRate_saddleField_real (lam : ℝ) :
    ¬ IsKoopmanPDE saddleField saddleDomain lam (attractionRate saddleField) := by
  rw [isKoopmanPDE_iff]
  intro hpde
  have hp0 : planarVec2 0 0 ∈ saddleDomain := by rw [mem_saddleDomain_iff, planarVec2_one]; norm_num
  have hp1 : planarVec2 0 (1 / 2) ∈ saddleDomain := by
    rw [mem_saddleDomain_iff, planarVec2_one]; norm_num
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 1 ^ 2 < 2 / 3} :=
    isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).pow 2) continuous_const
  have heq_of : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p 1 ^ 2 < 2 / 3 →
      fderiv ℝ (attractionRate saddleField) p =
        fderiv ℝ (fun q ↦ -1 + 3 * q 1 ^ 2) p := fun hp ↦
    Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact attractionRate_saddleField_eq_of_sq_le hq.le)
  have hpde0 := hpde (planarVec2 0 0) hp0
  have hlt0 : (planarVec2 0 0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 < 2 / 3 := by
    simp only [planarVec2_one]; norm_num
  rw [koopmanGenOp_def, heq_of hlt0, ← koopmanGenOp_def, koopmanGenOp_saddleField_candidate,
    attractionRate_saddleField_eq_of_sq_le hlt0.le, planarVec2_one] at hpde0
  have hlam : lam = 0 := by linarith
  have hpde1 := hpde (planarVec2 0 (1 / 2)) hp1
  have hlt1 : (planarVec2 0 (1 / 2) : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 < 2 / 3 := by
    simp only [planarVec2_one]; norm_num
  rw [koopmanGenOp_def, heq_of hlt1, ← koopmanGenOp_def, koopmanGenOp_saddleField_candidate,
    hlam, zero_mul, planarVec2_one] at hpde1
  norm_num at hpde1

/-- Flow-level obstruction: `attractionRate saddleField` does not satisfy `φ(F_t(p)) = e^{λ t} φ(p)`
along `saddleFlow` on `saddleDomain` for any `λ ∈ ℂ`. -/
theorem not_flow_equivariant_attractionRate_saddleField (lam : ℂ) :
    ¬ (∀ t : ℝ, ∀ p ∈ saddleDomain,
      (attractionRate saddleField (saddleFlow t p) : ℂ) =
        Complex.exp (lam * (t : ℂ)) * (attractionRate saddleField p : ℂ)) := by
  intro heq
  have hp0 : planarVec2 0 0 ∈ saddleDomain := by rw [mem_saddleDomain_iff, planarVec2_one]; norm_num
  have hp1 : planarVec2 0 (1 / 2) ∈ saddleDomain := by
    rw [mem_saddleDomain_iff, planarVec2_one]; norm_num
  have hflow0 : saddleFlow 1 (planarVec2 0 0) = planarVec2 0 0 := by
    apply planarVec2_ext <;> simp
  have h0 := heq 1 (planarVec2 0 0) hp0
  rw [hflow0, attractionRate_saddleField_eq_of_sq_le (by simp [planarVec2_one]; norm_num)] at h0
  simp only [planarVec2_one] at h0
  have hexp1 : Complex.exp (lam * ((1 : ℝ) : ℂ)) = 1 := by
    have h0' : (-1 : ℂ) = Complex.exp (lam * ((1 : ℝ) : ℂ)) * (-1 : ℂ) := by simpa using h0
    have hmul : (Complex.exp (lam * ((1 : ℝ) : ℂ)) - 1) * (-1 : ℂ) = 0 := by
      linear_combination -h0'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by norm_num))
  have h1 := heq 1 (planarVec2 0 (1 / 2)) hp1
  rw [hexp1, one_mul] at h1
  have h1r : attractionRate saddleField (saddleFlow 1 (planarVec2 0 (1 / 2))) =
      attractionRate saddleField (planarVec2 0 (1 / 2)) := Complex.ofReal_injective h1
  have hbase : attractionRate saddleField (planarVec2 0 (1 / 2)) = -1 / 4 := by
    rw [attractionRate_saddleField_eq_of_sq_le (by rw [planarVec2_one]; norm_num), planarVec2_one]
    norm_num
  have hs1 : (saddleFlow 1 (planarVec2 0 (1 / 2)) 1) ^ 2 =
      (1 / 4 : ℝ) / ((3 / 4 : ℝ) * Real.exp 2 + 1 / 4) := by
    rw [saddleFlow_apply_one, div_pow, Real.sq_sqrt (saddleDenom_pos hp1 1).le, planarVec2_one]
    ring
  have hlt : (saddleFlow 1 (planarVec2 0 (1 / 2)) 1) ^ 2 < 2 / 3 := by
    rw [hs1, div_lt_iff₀ (by linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)])]
    linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
  rw [attractionRate_saddleField_eq_of_sq_le hlt.le, hs1, hbase] at h1r
  have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hden : 0 < (3 / 4 : ℝ) * Real.exp 2 + 1 / 4 := by linarith
  have hzero : 3 * ((1 / 4 : ℝ) / ((3 / 4 : ℝ) * Real.exp 2 + 1 / 4)) = 3 / 4 := by linarith
  field_simp [hden.ne'] at hzero
  linarith

end EulerianStrainAndNonKEIG

/-! ### 4. Appendix A Koopman Eigenfunctions and Uncountable Multiplicity -/

section AppendixA

/-- Transverse ratio `R(y) = 3 y^2 / (1 - y^2)` appearing in Eq. (33) and Appendix A. -/
noncomputable def saddleRatio (y : ℝ) : ℝ := 3 * y ^ 2 / (1 - y ^ 2)

theorem saddleRatio_def : saddleRatio = fun y : ℝ ↦ 3 * y ^ 2 / (1 - y ^ 2) := by rfl

@[simp]
theorem saddleRatio_apply (y : ℝ) : saddleRatio y = 3 * y ^ 2 / (1 - y ^ 2) := by rfl

theorem saddleRatio_pos {y : ℝ} (hy1 : |y| < 1) (hy0 : y ≠ 0) : 0 < saddleRatio y := by
  have hy2 : y ^ 2 < 1 := by nlinarith [sq_abs y, abs_nonneg y]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hy0)) (sub_pos.mpr hy2)

theorem saddleRatio_pos_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddlePuncturedDomain) :
    0 < saddleRatio (p 1) :=
  saddleRatio_pos hp.1 hp.2

theorem hasDerivAt_saddleRatio {y : ℝ} (hy1 : |y| < 1) :
    HasDerivAt saddleRatio (6 * y / (1 - y ^ 2) ^ 2) y := by
  have hy2 : y ^ 2 < 1 := by nlinarith [sq_abs y, abs_nonneg y]
  have hne : 1 - y ^ 2 ≠ 0 := (sub_pos.mpr hy2).ne'
  have hy_pow := hasDerivAt_pow 2 y
  have hnum : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2) (6 * y) y :=
    (hy_pow.const_mul (3 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * y) y :=
    ((hasDerivAt_const y (1 : ℝ)).fun_sub hy_pow).congr_deriv (by ring)
  refine (hnum.fun_div hden hne).congr_deriv ?_
  field_simp [hne]; ring

/-- Transverse invariant `s(x, y) = x √(3 y^2 / (1 - y^2))` of the nonlinear saddle flow. -/
noncomputable def saddleInvariant (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * Real.sqrt (saddleRatio (p 1))

theorem saddleInvariant_def :
    saddleInvariant = fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 * Real.sqrt (saddleRatio (p 1)) := by
  rfl

@[simp]
theorem saddleInvariant_apply (p : EuclideanSpace ℝ (Fin 2)) :
    saddleInvariant p = p 0 * Real.sqrt (saddleRatio (p 1)) := by rfl

/-- Pullback time coordinate `r*(x, y) = -(1/2) log(3 y^2 / (1 - y^2))` bridging `saddleKEIG` to
`characteristicKEIGReal` and `characteristicKEIGComplex`. -/
noncomputable def saddlePullbackTime (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (saddleRatio (p 1))

theorem saddlePullbackTime_def :
    saddlePullbackTime = fun p : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / 2 : ℝ) * Real.log (saddleRatio (p 1)) := by rfl

@[simp]
theorem saddlePullbackTime_apply (p : EuclideanSpace ℝ (Fin 2)) :
    saddlePullbackTime p = -(1 / 2 : ℝ) * Real.log (saddleRatio (p 1)) := by rfl

/-- Real Section 5 / Appendix A Koopman eigenfunction `φ_λ(x, y) = h(s(x, y)) R(y)^{-λ/2}`
(Eq. (33)). -/
noncomputable def saddleKEIGReal (h : ℝ → ℝ) (lam : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  h (saddleInvariant p) * (saddleRatio (p 1)) ^ (-lam / 2)

theorem saddleKEIGReal_def :
    saddleKEIGReal = fun h lam p ↦
      h (saddleInvariant p) * (saddleRatio (p 1)) ^ (-lam / 2) := by rfl

@[simp]
theorem saddleKEIGReal_apply (h : ℝ → ℝ) (lam : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    saddleKEIGReal h lam p = h (saddleInvariant p) * (saddleRatio (p 1)) ^ (-lam / 2) := by rfl

/-- Complex Section 5 / Appendix A Koopman eigenfunction `φ_λ(x, y) = h(s(x, y)) R(y)^{-λ/2}`
(Eq. (33)). -/
noncomputable def saddleKEIGComplex (h : ℝ → ℂ) (lam : ℂ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  h (saddleInvariant p) * ((saddleRatio (p 1) : ℂ) ^ (-lam / 2))

theorem saddleKEIGComplex_def :
    saddleKEIGComplex = fun h lam p ↦
      h (saddleInvariant p) * ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) := by rfl

@[simp]
theorem saddleKEIGComplex_apply (h : ℝ → ℂ) (lam : ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    saddleKEIGComplex h lam p =
      h (saddleInvariant p) * ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) := by rfl

/-- Bridge from `saddleKEIGReal` to `characteristicKEIGReal` on `saddlePuncturedDomain`. -/
theorem saddleKEIGReal_eq_characteristicKEIGReal (h : ℝ → ℝ) (lam : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddlePuncturedDomain) :
    saddleKEIGReal h lam p =
      characteristicKEIGReal h saddleInvariant saddlePullbackTime lam p := by
  have hR : 0 < saddleRatio (p 1) := saddleRatio_pos_of_mem hp
  rw [saddleKEIGReal_apply, characteristicKEIGReal_apply, saddlePullbackTime_apply,
    Real.rpow_def_of_pos hR]
  congr 2; ring

/-- Bridge from `saddleKEIGComplex` to `characteristicKEIGComplex` on `saddlePuncturedDomain`. -/
theorem saddleKEIGComplex_eq_characteristicKEIGComplex (h : ℝ → ℂ) (lam : ℂ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddlePuncturedDomain) :
    saddleKEIGComplex h lam p =
      characteristicKEIGComplex h saddleInvariant saddlePullbackTime lam p := by
  have hR : 0 < saddleRatio (p 1) := saddleRatio_pos_of_mem hp
  have hRc : (saddleRatio (p 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [saddleKEIGComplex_apply, characteristicKEIGComplex_apply, saddlePullbackTime_apply,
    Complex.cpow_def_of_ne_zero hRc, ← Complex.ofReal_log hR.le]
  congr 2; push_cast; ring

private lemma hasFDerivAt_saddleInvariant {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) :
    HasFDerivAt saddleInvariant
      ((Real.sqrt (saddleRatio (p 1))) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (p 0 * ((1 / 2 : ℝ) * (Real.sqrt (saddleRatio (p 1)))⁻¹ *
          (6 * p 1 / (1 - p 1 ^ 2) ^ 2))) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hR : 0 < saddleRatio (p 1) := saddleRatio_pos_of_mem hp
  have hsqrt := (hasDerivAt_saddleRatio hp.1).sqrt hR.ne'
  have hproj1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) p := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hsqrt_f := hsqrt.comp_hasFDerivAt p hproj1
  have h0_f : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) p := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  refine (h0_f.mul hsqrt_f).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

private lemma hasFDerivAt_saddleRatio_rpow (lam : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (saddleRatio (q 1)) ^ (-lam / 2))
      ((-(lam / 2) * (saddleRatio (p 1))⁻¹ * (saddleRatio (p 1)) ^ (-lam / 2) *
        (6 * p 1 / (1 - p 1 ^ 2) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hR : 0 < saddleRatio (p 1) := saddleRatio_pos_of_mem hp
  have hrpow := Real.hasDerivAt_rpow_const (p := -lam / 2) (Or.inl hR.ne')
  have hcomp := hrpow.comp (p 1) (hasDerivAt_saddleRatio hp.1)
  have heq : (-lam / 2) * (saddleRatio (p 1)) ^ (-lam / 2 - 1) * (6 * p 1 / (1 - p 1 ^ 2) ^ 2) =
      -(lam / 2) * (saddleRatio (p 1))⁻¹ * (saddleRatio (p 1)) ^ (-lam / 2) *
        (6 * p 1 / (1 - p 1 ^ 2) ^ 2) := by
    rw [Real.rpow_sub_one hR.ne']; ring
  exact ((heq ▸ hcomp).comp_hasFDerivAt p
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)

private lemma hasFDerivAt_saddleRatio_cpow (lam : ℂ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (saddleRatio (q 1) : ℂ) ^ (-lam / 2))
      ((-(lam / 2) * ((saddleRatio (p 1) : ℂ))⁻¹ * ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) *
        ((6 * p 1 / (1 - p 1 ^ 2) ^ 2 : ℝ) : ℂ)) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1))) p := by
  have hR : 0 < saddleRatio (p 1) := saddleRatio_pos_of_mem hp
  have hlog := (hasDerivAt_saddleRatio hp.1).log hR.ne'
  have hlog_c : HasDerivAt (fun y : ℝ ↦ (Real.log (saddleRatio y) : ℂ))
      (((6 * p 1 / (1 - p 1 ^ 2) ^ 2) / saddleRatio (p 1) : ℝ) : ℂ) (p 1) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (p 1) hlog).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ Complex.ofRealCLM_apply _)
  have hmul := hlog_c.mul_const (-lam / 2)
  have hexp : HasDerivAt
      (fun y : ℝ ↦ Complex.exp ((Real.log (saddleRatio y) : ℂ) * (-lam / 2)))
      (Complex.exp ((Real.log (saddleRatio (p 1)) : ℂ) * (-lam / 2)) *
        ((((6 * p 1 / (1 - p 1 ^ 2) ^ 2) / saddleRatio (p 1) : ℝ) : ℂ) * (-lam / 2)))
      (p 1) :=
    ((Complex.hasDerivAt_exp _).scomp (p 1) hmul).congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hev : (fun y : ℝ ↦ Complex.exp ((Real.log (saddleRatio y) : ℂ) * (-lam / 2))) =ᶠ[𝓝 (p 1)]
      (fun y : ℝ ↦ (saddleRatio y : ℂ) ^ (-lam / 2)) := by
    have hopen_y : IsOpen {y : ℝ | |y| < 1 ∧ y ≠ 0} :=
      (isOpen_lt continuous_abs continuous_const).inter isClosed_singleton.isOpen_compl
    filter_upwards [hopen_y.mem_nhds hp] with y hy
    have hRy : 0 < saddleRatio y := saddleRatio_pos hy.1 hy.2
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hRy.ne'),
      ← Complex.ofReal_log hRy.le]
  have hexp' := hexp.congr_of_eventuallyEq hev.symm
  have hproj1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) p := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hcomp := (hexp'.hasFDerivAt.comp p hproj1).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine hcomp.congr_fderiv ?_
  ext v
  have hRc : (saddleRatio (p 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [Complex.cpow_def_of_ne_zero hRc, ← Complex.ofReal_log hR.le]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_div]
  ring

/-- Total Fréchet derivative of `saddleKEIGReal h lam` on `saddlePuncturedDomain`. -/
theorem hasFDerivAt_saddleKEIGReal {h : ℝ → ℝ} {dh : ℝ} (lam : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (hh : HasDerivAt h dh (saddleInvariant p)) :
    HasFDerivAt (saddleKEIGReal h lam)
      ((dh * (saddleRatio (p 1)) ^ (-lam / 2) * Real.sqrt (saddleRatio (p 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (dh * p 0 * (1 / 2 : ℝ) * (Real.sqrt (saddleRatio (p 1)))⁻¹ *
            (saddleRatio (p 1)) ^ (-lam / 2) * (6 * p 1 / (1 - p 1 ^ 2) ^ 2) -
          h (saddleInvariant p) * (lam / 2) * (saddleRatio (p 1))⁻¹ *
            (saddleRatio (p 1)) ^ (-lam / 2) * (6 * p 1 / (1 - p 1 ^ 2) ^ 2)) •
          EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hhs := hh.comp_hasFDerivAt p (hasFDerivAt_saddleInvariant hp)
  have hprod := hhs.mul (hasFDerivAt_saddleRatio_rpow lam hp)
  change HasFDerivAt (saddleKEIGReal h lam) _ p at hprod
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

/-- Total real Fréchet derivative of `saddleKEIGComplex h lam` on `saddlePuncturedDomain`. -/
theorem hasFDerivAt_saddleKEIGComplex {h : ℝ → ℂ} {dh : ℂ} (lam : ℂ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddlePuncturedDomain)
    (hh : HasDerivAt h dh (saddleInvariant p)) :
    HasFDerivAt (saddleKEIGComplex h lam)
      ((dh * ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) *
          (Real.sqrt (saddleRatio (p 1)) : ℂ)) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0)) +
        (dh * (p 0 : ℂ) * (1 / 2 : ℂ) * ((Real.sqrt (saddleRatio (p 1)) : ℂ))⁻¹ *
            ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) * ((6 * p 1 / (1 - p 1 ^ 2) ^ 2 : ℝ) : ℂ) -
          h (saddleInvariant p) * (lam / 2) * ((saddleRatio (p 1) : ℂ))⁻¹ *
            ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) * ((6 * p 1 / (1 - p 1 ^ 2) ^ 2 : ℝ) : ℂ)) •
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1))) p := by
  have hhs : HasFDerivAt (fun q ↦ h (saddleInvariant q))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dh).comp
        ((Real.sqrt (saddleRatio (p 1))) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (p 0 * ((1 / 2 : ℝ) * (Real.sqrt (saddleRatio (p 1)))⁻¹ *
            (6 * p 1 / (1 - p 1 ^ 2) ^ 2))) • EuclideanSpace.proj (𝕜 := ℝ) 1)) p :=
    hh.hasFDerivAt.comp p (hasFDerivAt_saddleInvariant hp)
  have hprod := hhs.mul (hasFDerivAt_saddleRatio_cpow lam hp)
  change HasFDerivAt (saddleKEIGComplex h lam) _ p at hprod
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

theorem differentiableAt_saddleKEIGReal {h : ℝ → ℝ} (lam : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (hh : DifferentiableAt ℝ h (saddleInvariant p)) :
    DifferentiableAt ℝ (saddleKEIGReal h lam) p :=
  (hasFDerivAt_saddleKEIGReal lam hp hh.hasDerivAt).differentiableAt

theorem differentiableAt_saddleKEIGComplex {h : ℝ → ℂ} (lam : ℂ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (hh : DifferentiableAt ℝ h (saddleInvariant p)) :
    DifferentiableAt ℝ (saddleKEIGComplex h lam) p :=
  (hasFDerivAt_saddleKEIGComplex lam hp hh.hasDerivAt).differentiableAt

/-- Direct partial derivative `∂_x φ_λ` (Appendix A, ``, `main.tex`
lines 1156--1160), real version. -/
theorem partialX_saddleKEIGReal {h : ℝ → ℝ} {dh : ℝ} (lam : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (hh : HasDerivAt h dh (saddleInvariant p)) :
    partialX (saddleKEIGReal h lam) p =
      dh * (saddleRatio (p 1)) ^ (-lam / 2) * Real.sqrt (saddleRatio (p 1)) := by
  have hf := hasFDerivAt_saddleKEIGReal lam hp hh
  rw [partialX_eq_fderiv_single hf.differentiableAt, hf.fderiv]
  simp [EuclideanSpace.single]

/-- Direct partial derivative `∂_y φ_λ` (Appendix A, ``, `main.tex`
lines 1162--1170, correcting the sign typo `+ h λ / 2` to `- h λ / 2`), real version. -/
theorem partialY_saddleKEIGReal {h : ℝ → ℝ} {dh : ℝ} (lam : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (hh : HasDerivAt h dh (saddleInvariant p)) :
    partialY (saddleKEIGReal h lam) p =
      dh * p 0 * (1 / 2 : ℝ) * (Real.sqrt (saddleRatio (p 1)))⁻¹ *
          (saddleRatio (p 1)) ^ (-lam / 2) * (6 * p 1 / (1 - p 1 ^ 2) ^ 2) -
        h (saddleInvariant p) * (lam / 2) * (saddleRatio (p 1))⁻¹ *
          (saddleRatio (p 1)) ^ (-lam / 2) * (6 * p 1 / (1 - p 1 ^ 2) ^ 2) := by
  have hf := hasFDerivAt_saddleKEIGReal lam hp hh
  rw [partialY_eq_fderiv_single hf.differentiableAt, hf.fderiv]
  simp [EuclideanSpace.single]

/-- Direct partial derivative `∂_x φ_λ` (Appendix A, ``, `main.tex`
lines 1156--1160), complex version. -/
theorem partialX_saddleKEIGComplex {h : ℝ → ℂ} {dh : ℂ} (lam : ℂ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (hh : HasDerivAt h dh (saddleInvariant p)) :
    partialX (saddleKEIGComplex h lam) p =
      dh * ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) * (Real.sqrt (saddleRatio (p 1)) : ℂ) := by
  have hf := hasFDerivAt_saddleKEIGComplex lam hp hh
  rw [partialX_eq_fderiv_single hf.differentiableAt, hf.fderiv]
  simp [EuclideanSpace.single]

/-- Direct partial derivative `∂_y φ_λ` (Appendix A, ``, `main.tex`
lines 1162--1170, with corrected sign), complex version. -/
theorem partialY_saddleKEIGComplex {h : ℝ → ℂ} {dh : ℂ} (lam : ℂ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (hh : HasDerivAt h dh (saddleInvariant p)) :
    partialY (saddleKEIGComplex h lam) p =
      dh * (p 0 : ℂ) * (1 / 2 : ℂ) * ((Real.sqrt (saddleRatio (p 1)) : ℂ))⁻¹ *
          ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) * ((6 * p 1 / (1 - p 1 ^ 2) ^ 2 : ℝ) : ℂ) -
        h (saddleInvariant p) * (lam / 2) * ((saddleRatio (p 1) : ℂ))⁻¹ *
          ((saddleRatio (p 1) : ℂ) ^ (-lam / 2)) * ((6 * p 1 / (1 - p 1 ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hf := hasFDerivAt_saddleKEIGComplex lam hp hh
  rw [partialY_eq_fderiv_single hf.differentiableAt, hf.fderiv]
  simp [EuclideanSpace.single]

/-- Key algebraic cancellation identity (Appendix A, `main.tex` lines 1188--1196): holds for both
`y > 0` and `y < 0` on `0 < |y| < 1`. -/
theorem saddle_appendix_cancellation {y : ℝ} (hy1 : |y| < 1) (hy0 : y ≠ 0) :
    (1 / 2 : ℝ) * (Real.sqrt (saddleRatio y))⁻¹ * (6 * y / (1 - y ^ 2) ^ 2) * (-y + y ^ 3) =
      -Real.sqrt (saddleRatio y) := by
  have hR : 0 < saddleRatio y := saddleRatio_pos hy1 hy0
  have hy2 : 1 - y ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith [sq_abs y, abs_nonneg y])).ne'
  have hinv : (Real.sqrt (saddleRatio y))⁻¹ = Real.sqrt (saddleRatio y) / saddleRatio y := by
    rw [eq_div_iff hR.ne', inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hR).ne',
      Real.mul_self_sqrt hR.le]
  rw [hinv, saddleRatio_apply]
  field_simp [hy0, hy2]; ring

/-- Direct PDE verification for `saddleKEIGReal` on `saddlePuncturedDomain` (Appendix A,
`` and `main.tex` lines 1176--1204). -/
theorem koopmanGenOp_saddleKEIGReal {h : ℝ → ℝ} {dh : ℝ} (lam : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (hh : HasDerivAt h dh (saddleInvariant p)) :
    koopmanGenOp saddleField (saddleKEIGReal h lam) p = lam * saddleKEIGReal h lam p := by
  have hdiff := differentiableAt_saddleKEIGReal lam hp hh.differentiableAt
  rw [koopmanGenOp_fin_two hdiff, saddleField_apply_zero, saddleField_apply_one,
    partialX_saddleKEIGReal lam hp hh, partialY_saddleKEIGReal lam hp hh]
  have hcancel := saddle_appendix_cancellation hp.1 hp.2
  have hy2 : 1 - p 1 ^ 2 ≠ 0 := (one_sub_sq_pos_of_mem_saddleDomain hp.1).ne'
  have hsec : -(lam / 2) * (saddleRatio (p 1))⁻¹ * (6 * p 1 / (1 - p 1 ^ 2) ^ 2) *
      (-p 1 + p 1 ^ 3) = lam := by
    rw [saddleRatio_apply]; field_simp [hp.2, hy2]; ring
  simp only [smul_eq_mul, saddleKEIGReal_apply]
  linear_combination (dh * p 0 * (saddleRatio (p 1)) ^ (-lam / 2)) * hcancel +
    (h (saddleInvariant p) * (saddleRatio (p 1)) ^ (-lam / 2)) * hsec

/-- Direct PDE verification for `saddleKEIGComplex` on `saddlePuncturedDomain` (Appendix A,
`` and `main.tex` lines 1176--1204). -/
theorem koopmanGenOp_saddleKEIGComplex {h : ℝ → ℂ} {dh : ℂ} (lam : ℂ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddlePuncturedDomain)
    (hh : HasDerivAt h dh (saddleInvariant p)) :
    koopmanGenOp saddleField (saddleKEIGComplex h lam) p = lam * saddleKEIGComplex h lam p := by
  have hdiff := differentiableAt_saddleKEIGComplex lam hp hh.differentiableAt
  rw [koopmanGenOp_fin_two hdiff, saddleField_apply_zero, saddleField_apply_one,
    partialX_saddleKEIGComplex lam hp hh, partialY_saddleKEIGComplex lam hp hh]
  have hcancel := congrArg (fun r : ℝ ↦ (r : ℂ)) (saddle_appendix_cancellation hp.1 hp.2)
  push_cast at hcancel
  have hy2 : 1 - p 1 ^ 2 ≠ 0 := (one_sub_sq_pos_of_mem_saddleDomain hp.1).ne'
  have hsec_r : -(1 / 2 : ℝ) * (saddleRatio (p 1))⁻¹ * (6 * p 1 / (1 - p 1 ^ 2) ^ 2) *
      (-p 1 + p 1 ^ 3) = 1 := by
    rw [saddleRatio_apply]; field_simp [hp.2, hy2]; ring
  have hsec_c := congrArg (fun r : ℝ ↦ (r : ℂ)) hsec_r
  push_cast at hsec_c
  have hsec : -(lam / 2) * ((saddleRatio (p 1) : ℂ))⁻¹ *
      ((6 * p 1 / (1 - p 1 ^ 2) ^ 2 : ℝ) : ℂ) * ((-p 1 + p 1 ^ 3 : ℝ) : ℂ) = lam := by
    push_cast
    linear_combination lam * hsec_c
  simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_pow,
    saddleKEIGComplex_apply]
  push_cast at hsec ⊢
  linear_combination (dh * (p 0 : ℂ) * ((saddleRatio (p 1) : ℂ) ^ (-lam / 2))) * hcancel +
    (h (saddleInvariant p) * ((saddleRatio (p 1) : ℂ) ^ (-lam / 2))) * hsec

theorem isKoopmanPDE_saddleKEIGReal {h : ℝ → ℝ} (lam : ℝ)
    (hh : ∀ p ∈ saddlePuncturedDomain, DifferentiableAt ℝ h (saddleInvariant p)) :
    IsKoopmanPDE saddleField saddlePuncturedDomain lam (saddleKEIGReal h lam) :=
  isKoopmanPDE_iff.mpr fun p hp ↦ koopmanGenOp_saddleKEIGReal lam hp (hh p hp).hasDerivAt

theorem isKoopmanPDE_saddleKEIGComplex {h : ℝ → ℂ} (lam : ℂ)
    (hh : ∀ p ∈ saddlePuncturedDomain, DifferentiableAt ℝ h (saddleInvariant p)) :
    IsKoopmanPDE saddleField saddlePuncturedDomain lam (saddleKEIGComplex h lam) :=
  isKoopmanPDE_iff.mpr fun p hp ↦ koopmanGenOp_saddleKEIGComplex lam hp (hh p hp).hasDerivAt

/-- Transformation of `saddleRatio` along `saddleFlow`: `R(y(t)) = e^{-2t} R(y)`. -/
theorem saddleRatio_saddleFlow {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain) (t : ℝ) :
    saddleRatio (saddleFlow t p 1) = Real.exp (-2 * t) * saddleRatio (p 1) := by
  rw [saddleFlow_apply_one, saddleRatio_apply, saddleRatio_apply]
  set y : ℝ := p 1
  set D : ℝ := (1 - y ^ 2) * Real.exp (2 * t) + y ^ 2
  have hD : 0 < D := saddleDenom_pos hp t
  have h1y : 1 - y ^ 2 ≠ 0 := (one_sub_sq_pos_of_mem_saddleDomain hp).ne'
  have hysq : (y / Real.sqrt D) ^ 2 = y ^ 2 / D := by rw [div_pow, Real.sq_sqrt hD.le]
  have h1sub : 1 - (y / Real.sqrt D) ^ 2 = (1 - y ^ 2) * Real.exp (2 * t) / D := by
    rw [hysq]; field_simp [hD.ne']; ring
  rw [h1sub, hysq]
  have hexp : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [hexp]
  field_simp [hD.ne', h1y, (Real.exp_pos (2 * t)).ne']

/-- Exact invariance of `saddleInvariant` along `saddleFlow` on `saddleDomain`. -/
theorem saddleInvariant_saddleFlow {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ saddleDomain)
    (t : ℝ) : saddleInvariant (saddleFlow t p) = saddleInvariant p := by
  rw [saddleInvariant_apply, saddleInvariant_apply, saddleFlow_apply_zero,
    saddleRatio_saddleFlow hp t]
  have hexp : Real.exp (-2 * t) = (Real.exp (-t)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.sqrt_mul (Real.exp_pos (-2 * t)).le, hexp, Real.sqrt_sq (Real.exp_pos (-t)).le]
  have hmul : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (p 0 * Real.sqrt (saddleRatio (p 1))) * hmul

/-- Exact flow equivariance of `saddleKEIGReal` on `saddlePuncturedDomain` for ANY `h : ℝ → ℝ`
(without any differentiability assumption on `h`). -/
theorem saddleKEIGReal_saddleFlow (h : ℝ → ℝ) (lam : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (t : ℝ) :
    saddleKEIGReal h lam (saddleFlow t p) = Real.exp (lam * t) * saddleKEIGReal h lam p := by
  have hR : 0 < saddleRatio (p 1) := saddleRatio_pos_of_mem hp
  rw [saddleKEIGReal_apply, saddleKEIGReal_apply, saddleInvariant_saddleFlow hp.1 t,
    saddleRatio_saddleFlow hp.1 t, Real.mul_rpow (Real.exp_pos (-2 * t)).le hR.le,
    ← Real.exp_mul]
  rw [show (-2 * t) * (-lam / 2) = lam * t by ring]
  ring

/-- Exact flow equivariance of `saddleKEIGComplex` on `saddlePuncturedDomain` for ANY `h : ℝ → ℂ`
(without any differentiability assumption on `h`). -/
theorem saddleKEIGComplex_saddleFlow (h : ℝ → ℂ) (lam : ℂ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (t : ℝ) :
    saddleKEIGComplex h lam (saddleFlow t p) =
      Complex.exp (lam * (t : ℂ)) * saddleKEIGComplex h lam p := by
  have hR : 0 < saddleRatio (p 1) := saddleRatio_pos_of_mem hp
  rw [saddleKEIGComplex_apply, saddleKEIGComplex_apply, saddleInvariant_saddleFlow hp.1 t,
    saddleRatio_saddleFlow hp.1 t, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (Real.exp_pos (-2 * t)).le hR.le]
  have hcexp : ((Real.exp (-2 * t) : ℝ) : ℂ) ^ (-lam / 2) = Complex.exp (lam * (t : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-2 * t)).ne'),
      ← Complex.ofReal_log (Real.exp_pos (-2 * t)).le, Real.log_exp]
    congr 1; push_cast; ring
  rw [hcexp]; ring

/-- Constant function `-1` is a Koopman eigenfunction with `λ = 0` and `h(s) = -1` (line 539). -/
theorem saddleKEIGReal_const_neg_one (p : EuclideanSpace ℝ (Fin 2)) :
    saddleKEIGReal (fun _ ↦ (-1 : ℝ)) 0 p = -1 := by
  simp [saddleKEIGReal_apply]

theorem saddleKEIGComplex_const_neg_one (p : EuclideanSpace ℝ (Fin 2)) :
    saddleKEIGComplex (fun _ ↦ (-1 : ℂ)) 0 p = -1 := by
  simp [saddleKEIGComplex_apply]

theorem isKoopmanPDE_const_neg_one_real :
    IsKoopmanPDE saddleField saddleDomain (0 : ℝ) (fun _ ↦ (-1 : ℝ)) :=
  isKoopmanPDE_const_zero saddleField saddleDomain (-1 : ℝ)

theorem isKoopmanPDE_const_neg_one_complex :
    IsKoopmanPDE saddleField saddleDomain (0 : ℂ) (fun _ ↦ (-1 : ℂ)) :=
  isKoopmanPDE_const_zero saddleField saddleDomain (-1 : ℂ)

/-- Canonical reference point `(0, 1/2) ∈ M_+` with `R(1/2) = 1` for unit normalization. -/
noncomputable def saddleBasePoint : EuclideanSpace ℝ (Fin 2) := planarVec2 0 (1 / 2)

theorem saddleBasePoint_def : saddleBasePoint = planarVec2 0 (1 / 2) := by rfl

@[simp]
theorem saddleBasePoint_apply_zero : saddleBasePoint 0 = 0 := by simp [saddleBasePoint_def]

@[simp]
theorem saddleBasePoint_apply_one : saddleBasePoint 1 = 1 / 2 := by simp [saddleBasePoint_def]

theorem saddleBasePoint_mem_saddlePuncturedDomain : saddleBasePoint ∈ saddlePuncturedDomain := by
  rw [mem_saddlePuncturedDomain_iff, saddleBasePoint_apply_one]; norm_num

theorem saddleRatio_half : saddleRatio (1 / 2) = 1 := by
  rw [saddleRatio_apply]; norm_num

theorem saddleKEIGComplex_slice_half (h : ℝ → ℂ) (lam : ℂ) (x : ℝ) :
    saddleKEIGComplex h lam (planarVec2 x (1 / 2)) = h x := by
  rw [saddleKEIGComplex_apply, saddleInvariant_apply, planarVec2_zero, planarVec2_one,
    saddleRatio_half]
  simp

/-- Smooth unit-normalized family `φ_{λ, c}` with `h_c(s) = exp(i c s)` showing uncountable
multiplicity of every eigenvalue `λ ∈ ℂ` (lines 375--377). -/
noncomputable def saddleMultiplicityFamily (lam : ℂ) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  saddleKEIGComplex (fun s ↦ Complex.exp (Complex.I * (c : ℂ) * (s : ℂ))) lam p

theorem saddleMultiplicityFamily_def (lam : ℂ) (c : ℝ) :
    saddleMultiplicityFamily lam c =
      saddleKEIGComplex (fun s ↦ Complex.exp (Complex.I * (c : ℂ) * (s : ℂ))) lam := by rfl

@[simp]
theorem saddleMultiplicityFamily_apply (lam : ℂ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    saddleMultiplicityFamily lam c p =
      saddleKEIGComplex (fun s ↦ Complex.exp (Complex.I * (c : ℂ) * (s : ℂ))) lam p := by rfl

private lemma hasDerivAt_complexExp_I_mul (c s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (u : ℂ)))
      (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (s : ℂ))) s := by
  have hc : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ Complex.ofRealCLM_apply _)
  have hmul : HasDerivAt (fun u : ℝ ↦ Complex.I * (c : ℂ) * (u : ℂ)) (Complex.I * (c : ℂ)) s := by
    simpa only [mul_one] using hc.const_mul (Complex.I * (c : ℂ))
  have hexp := (Complex.hasDerivAt_exp (Complex.I * (c : ℂ) * (s : ℂ))).scomp s hmul
  exact (hexp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp [smul_eq_mul, mul_comm])

theorem isKoopmanPDE_saddleMultiplicityFamily (lam : ℂ) (c : ℝ) :
    IsKoopmanPDE saddleField saddlePuncturedDomain lam (saddleMultiplicityFamily lam c) :=
  isKoopmanPDE_saddleKEIGComplex lam fun p _ ↦
    (hasDerivAt_complexExp_I_mul c (saddleInvariant p)).differentiableAt

theorem saddleMultiplicityFamily_saddleFlow (lam : ℂ) (c : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ saddlePuncturedDomain) (t : ℝ) :
    saddleMultiplicityFamily lam c (saddleFlow t p) =
      Complex.exp (lam * (t : ℂ)) * saddleMultiplicityFamily lam c p :=
  saddleKEIGComplex_saddleFlow _ lam hp t

theorem norm_saddleMultiplicityFamily_basePoint (lam : ℂ) (c : ℝ) :
    ‖saddleMultiplicityFamily lam c saddleBasePoint‖ = 1 := by
  rw [saddleMultiplicityFamily_apply, saddleBasePoint_def, saddleKEIGComplex_slice_half]
  simp

/-- Any two distinct members `c₁ ≠ c₂` of `saddleMultiplicityFamily lam` are pairwise
non-proportional on `saddlePuncturedDomain`. -/
theorem saddleMultiplicityFamily_not_proportional (lam : ℂ) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (α : ℂ) :
    ¬ Set.EqOn (saddleMultiplicityFamily lam c₁)
      (fun p ↦ α * saddleMultiplicityFamily lam c₂ p) saddlePuncturedDomain := by
  intro heq
  have hmem : ∀ x : ℝ, planarVec2 x (1 / 2) ∈ saddlePuncturedDomain := fun x ↦ by
    rw [mem_saddlePuncturedDomain_iff, planarVec2_one]; norm_num
  have hslice : ∀ x : ℝ, Complex.exp (Complex.I * (c₁ : ℂ) * (x : ℂ)) =
      α * Complex.exp (Complex.I * (c₂ : ℂ) * (x : ℂ)) := fun x ↦ by
    simpa only [saddleMultiplicityFamily_apply, saddleKEIGComplex_slice_half] using heq (hmem x)
  have hα : α = 1 := by
    have h0 := hslice 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
    exact h0.symm
  have hd1 := hasDerivAt_complexExp_I_mul c₁ 0
  have hd2 := ((hasDerivAt_complexExp_I_mul c₂ 0).const_mul α).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ hslice x)
  have heqd := hd1.unique hd2
  rw [hα] at heqd
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_mul] at heqd
  exact hc (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero heqd))

theorem saddleMultiplicityFamily_injective (lam : ℂ) :
    Function.Injective
      (fun c : ℝ ↦ saddlePuncturedDomain.domRestrict (saddleMultiplicityFamily lam c)) := by
  intro c₁ c₂ h
  by_contra hc
  apply saddleMultiplicityFamily_not_proportional lam hc 1
  intro p hp
  have hp' := congrFun h ⟨p, hp⟩
  simpa only [Set.domRestrict_apply] using hp'.trans (one_mul _).symm

/-- Every eigenvalue `λ ∈ ℂ` admits uncountably many unit-normalized pairwise non-proportional
smooth Koopman eigenfunctions on `saddlePuncturedDomain`. -/
theorem uncountable_saddleMultiplicityFamily (lam : ℂ) :
    Uncountable (Set.range
      (fun c : ℝ ↦ saddlePuncturedDomain.domRestrict (saddleMultiplicityFamily lam c))) := by
  rw [uncountable_iff_not_countable]
  intro hcnt
  have hinj : Function.Injective (fun c : ℝ ↦
      (⟨saddlePuncturedDomain.domRestrict (saddleMultiplicityFamily lam c),
        Set.mem_range_self c⟩ :
        Set.range (fun c : ℝ ↦
          saddlePuncturedDomain.domRestrict (saddleMultiplicityFamily lam c)))) :=
    fun c₁ c₂ h ↦ saddleMultiplicityFamily_injective lam (congrArg Subtype.val h)
  exact not_countable (hinj.countable)

end AppendixA

end Papers.arxiv_2109_12163
