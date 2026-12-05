module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Guo, Felix Dietrich, Tom Bertalan,
   Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li, "Personalized
   Algorithm Generation: A Case Study in Learning ODE Integrators", arXiv:2105.01303 (v1),
   https://arxiv.org/abs/2105.01303, DOI: https://doi.org/10.1137/21M1418629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01303.Architecture

/-!
# Van der Pol Oscillator and Brusselator Planar Benchmarks (`arXiv:2105.01303v1`, §4.4 & SM2)

Formalization under standard Lean axioms of the planar Van der Pol oscillator and Brusselator
systems, second-order scalar equivalence, equilibria, training/test boxes, out-of-distribution
equilibrium frontier, and third-order autonomous Taylor accuracy from Section 4.4 and Supplementary
Material SM2 of *Personalized Algorithm Generation: A Case Study in Learning ODE Integrators* by
Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis,
and Qianxiao Li (`results.tex` and
`supplementary_materials.tex`, `arXiv:2105.01303v1`).

## Main declarations

- **Van der Pol oscillator and planar equivalence** (`namespace Papers.arxiv_2105_01303`):
  - `vanDerPolField`, `vanDerPolTrainingBox`, `vanDerPolSymmTestBox`,
    `hasDerivAt_vanDerPolField_iff`, `forall_hasDerivAt_vanDerPolField_iff`,
    `vanDerPol_second_order_of_hasDerivAt`, `hasDerivAt_vanDerPolField_of_second_order`,
    `contDiff_vanDerPolField`, `vanDerPolField_zero`, `vanDerPolField_eq_zero_iff`,
    `vanDerPolField_ne_zero_of_mem_trainingBox`, `vanDerPolField_neg`,
    `hasDerivAt_neg_vanDerPolField_iff`, `vanDerPol_neg_mem_symmTestBox_iff`,
    `isBigO_autonomousTaylorStep_vanDerPolField`,
    `taylorOrderRegularizer_autonomousTaylorStep_vanDerPolField`,
    `exists_nonconst_orbit_vanDerPolField`.
- **The Brusselator and out-of-distribution equilibrium frontier**:
  - `brusselatorField`, `brusselatorEquilibrium`, `brusselatorTrainingBox`,
    `brusselatorLowerTestBox`, `forall_hasDerivAt_brusselatorField_iff`,
    `contDiff_brusselatorField`, `brusselatorField_add_ofLp`, `brusselatorField_eq_zero_iff`,
    `brusselatorField_eq_zero_iff_eq_brusselatorEquilibrium`,
    `exists_ne_brusselatorField_zero_eq_zero`, `brusselatorField_ne_zero_of_mem_trainingBox`,
    `brusselatorEquilibrium_mem_frontier_lowerTestBox`,
    `isBigO_autonomousTaylorStep_brusselatorField`,
    `taylorOrderRegularizer_autonomousTaylorStep_brusselatorField`,
    `exists_nonconst_orbit_brusselatorField`.

## Source correspondence

- `results.tex` (Section 4.4, ``,
  ``, ``,
  ``, `results.tex:261–398`): `vanDerPolField`,
  `forall_hasDerivAt_vanDerPolField_iff`, `vanDerPol_second_order_of_hasDerivAt`,
  `hasDerivAt_vanDerPolField_of_second_order`, `vanDerPolField_eq_zero_iff`,
  `vanDerPolField_ne_zero_of_mem_trainingBox`, `vanDerPolField_neg`,
  `isBigO_autonomousTaylorStep_vanDerPolField`, `brusselatorField`,
  `forall_hasDerivAt_brusselatorField_iff`, `brusselatorField_add_ofLp`,
  `brusselatorField_eq_zero_iff`, `brusselatorField_ne_zero_of_mem_trainingBox`,
  `isBigO_autonomousTaylorStep_brusselatorField`.
- `supplementary_materials.tex` (SM2 ``,
  ``, `supplementary_materials.tex:44–64`): `brusselatorEquilibrium`,
  `brusselatorLowerTestBox`, `brusselatorEquilibrium_mem_frontier_lowerTestBox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology
open scoped Asymptotics ContDiff NNReal

/-! ### Planar `EuclideanSpace ℝ (Fin 2)` Coordinate Helpers -/

section PlanarHelpers

private noncomputable def coordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma coordCLM_apply {d : ℕ} (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    coordCLM d i y = y.ofLp i := rfl

private lemma contDiff_ofLp_coord {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp i) :=
  (coordCLM d i).contDiff

private lemma euclideanSpace_fin2_eq_smul_single (a b : ℝ) :
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma ext_euclideanSpace_fin2 {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma hasDerivAt_euclideanSpace_fin2_iff {u v : ℝ → ℝ} {du dv t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![du, dv]) t ↔
      HasDerivAt u du t ∧ HasDerivAt v dv t := by
  refine ⟨fun hy ↦ ⟨(coordCLM 2 0).hasFDerivAt.comp_hasDerivAt t hy,
    (coordCLM 2 1).hasFDerivAt.comp_hasDerivAt t hy⟩, fun ⟨hu, hv⟩ ↦ ?_⟩
  have hcomb := (hu.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
    (hv.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  simpa only [← euclideanSpace_fin2_eq_smul_single] using hcomb
end PlanarHelpers

/-! ### Section 4.4: Van der Pol Oscillator and Second-Order Planar Equivalence -/
section VanDerPol

/-- Autonomous planar vector field of the Van der Pol oscillator on `EuclideanSpace ℝ (Fin 2)` with
damping/nonlinearity parameter `a : ℝ`, mapping `y = (u, v)` to `(v, a * (1 - u ^ 2) * v - u)`. -/
noncomputable def vanDerPolField (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![y.ofLp 1, a * (1 - (y.ofLp 0) ^ 2) * y.ofLp 1 - y.ofLp 0]

lemma vanDerPolField_def (a : ℝ) :
    vanDerPolField a = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![y.ofLp 1, a * (1 - (y.ofLp 0) ^ 2) * y.ofLp 1 - y.ofLp 0] := rfl
@[simp, grind =] lemma vanDerPolField_ofLp_zero (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolField a y).ofLp 0 = y.ofLp 1 := rfl
@[simp, grind =] lemma vanDerPolField_ofLp_one (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (vanDerPolField a y).ofLp 1 = a * (1 - (y.ofLp 0) ^ 2) * y.ofLp 1 - y.ofLp 0 := rfl

/-- Planar box `{y | y.ofLp 0 ∈ (-4, -3) ∧ y.ofLp 1 ∈ (0, 2)}` of Van der Pol training initial
conditions in `EuclideanSpace ℝ (Fin 2)`. -/
def vanDerPolTrainingBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Ioo (-4 : ℝ) (-3) ∧ y.ofLp 1 ∈ Ioo (0 : ℝ) 2}

lemma vanDerPolTrainingBox_def :
    vanDerPolTrainingBox =
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp 0 ∈ Ioo (-4 : ℝ) (-3) ∧ y.ofLp 1 ∈ Ioo (0 : ℝ) 2} := rfl
@[simp, grind =] lemma mem_vanDerPolTrainingBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ vanDerPolTrainingBox ↔ y.ofLp 0 ∈ Ioo (-4 : ℝ) (-3) ∧ y.ofLp 1 ∈ Ioo (0 : ℝ) 2 := Iff.rfl

/-- Odd-reflected planar box `{y | y.ofLp 0 ∈ (3, 4) ∧ y.ofLp 1 ∈ (-2, 0)}` of Van der Pol test
initial conditions in `EuclideanSpace ℝ (Fin 2)`. -/
def vanDerPolSymmTestBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Ioo (3 : ℝ) 4 ∧ y.ofLp 1 ∈ Ioo (-2 : ℝ) 0}

lemma vanDerPolSymmTestBox_def :
    vanDerPolSymmTestBox =
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp 0 ∈ Ioo (3 : ℝ) 4 ∧ y.ofLp 1 ∈ Ioo (-2 : ℝ) 0} := rfl
@[simp, grind =] lemma mem_vanDerPolSymmTestBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ vanDerPolSymmTestBox ↔ y.ofLp 0 ∈ Ioo (3 : ℝ) 4 ∧ y.ofLp 1 ∈ Ioo (-2 : ℝ) 0 := Iff.rfl

/-- Pointwise derivative equivalence between the planar Van der Pol vector ODE for
`y(s) = (u(s), v(s))` in `EuclideanSpace ℝ (Fin 2)` and the scalar first-order pair
`u'(t) = v(t)`, `v'(t) = a * (1 - u(t) ^ 2) * v(t) - u(t)`. -/
theorem hasDerivAt_vanDerPolField_iff {a : ℝ} {u v : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
      (vanDerPolField a ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t])) t ↔
      HasDerivAt u (v t) t ∧ HasDerivAt v (a * (1 - (u t) ^ 2) * v t - u t) t :=
  hasDerivAt_euclideanSpace_fin2_iff

/-- Global planar equivalence on `ℝ`: `y(t) = (u(t), v(t))` solves `y'(t) = vanDerPolField a (y t)`
for all `t : ℝ` if and only if `u'(t) = v(t)` and `v'(t) = a * (1 - u(t) ^ 2) * v(t) - u(t)` hold
for all `t : ℝ`. -/
theorem forall_hasDerivAt_vanDerPolField_iff {a : ℝ} {u v : ℝ → ℝ} :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
        (vanDerPolField a ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t])) t) ↔
      ∀ t : ℝ, HasDerivAt u (v t) t ∧ HasDerivAt v (a * (1 - (u t) ^ 2) * v t - u t) t :=
  forall_congr' fun _ ↦ hasDerivAt_vanDerPolField_iff

/-- Every global solution `y(t) = (u(t), v(t))` of the planar Van der Pol system satisfies
`v = deriv u` and the second-order scalar Van der Pol differential equation
`deriv (deriv u) t - a * (1 - (u t) ^ 2) * deriv u t + u t = 0` for all `t : ℝ`. -/
theorem vanDerPol_second_order_of_hasDerivAt {a : ℝ} {u v : ℝ → ℝ}
    (hy : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
      (vanDerPolField a ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t])) t) :
    v = deriv u ∧ ∀ t : ℝ, deriv (deriv u) t - a * (1 - (u t) ^ 2) * deriv u t + u t = 0 := by
  have hsys := forall_hasDerivAt_vanDerPolField_iff.mp hy
  have hv_eq : v = deriv u := funext fun t ↦ (hsys t).1.deriv.symm
  refine ⟨hv_eq, fun t ↦ ?_⟩
  have hdv : deriv (deriv u) t = a * (1 - (u t) ^ 2) * v t - u t := by
    rw [← hv_eq]; exact (hsys t).2.deriv
  rw [hdv, hv_eq]; ring

/-- Converse planar lift: any twice-differentiable scalar function `u : ℝ → ℝ` solving
`deriv (deriv u) t - a * (1 - (u t) ^ 2) * deriv u t + u t = 0` lifts via `v = deriv u` to a
global solution of the planar `vanDerPolField a` system on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDerivAt_vanDerPolField_of_second_order {a : ℝ} {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hdu : Differentiable ℝ (deriv u))
    (heq : ∀ t : ℝ, deriv (deriv u) t - a * (1 - (u t) ^ 2) * deriv u t + u t = 0) :
    ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, deriv u s])
        (vanDerPolField a ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, deriv u t])) t := by
  refine forall_hasDerivAt_vanDerPolField_iff.mpr fun t ↦ ⟨(hu t).hasDerivAt, ?_⟩
  have hdd : deriv (deriv u) t = a * (1 - (u t) ^ 2) * deriv u t - u t := by linarith [heq t]
  exact hdd ▸ (hdu t).hasDerivAt

/-- `vanDerPolField a` is `C^∞` (`ContDiff ℝ ⊤`) on `EuclideanSpace ℝ (Fin 2)` for every `a : ℝ`. -/
theorem contDiff_vanDerPolField (a : ℝ) : ContDiff ℝ ⊤ (vanDerPolField a) := by
  rw [vanDerPolField_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_ofLp_coord 1
  · have h0 := contDiff_ofLp_coord (d := 2) 0
    have h1 := contDiff_ofLp_coord (d := 2) 1
    exact ((contDiff_const.mul (contDiff_const.sub (h0.pow 2))).mul h1).sub h0

/-- `vanDerPolField a` vanishes at the origin `0 : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem vanDerPolField_zero (a : ℝ) : vanDerPolField a 0 = 0 := by
  refine ext_euclideanSpace_fin2 ?_ ?_ <;> simp

/-- Unique equilibrium of the Van der Pol oscillator: for every scalar parameter `a : ℝ`,
`vanDerPolField a y = 0` holds if and only if `y = 0`. -/
theorem vanDerPolField_eq_zero_iff (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField a y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ vanDerPolField_zero a⟩
  have h0 : y.ofLp 1 = 0 := by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
  have h1 : a * (1 - (y.ofLp 0) ^ 2) * y.ofLp 1 - y.ofLp 0 = 0 := by
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
  rw [h0, mul_zero, zero_sub, neg_eq_zero] at h1
  exact ext_euclideanSpace_fin2 h1 h0

/-- `vanDerPolField a y₀` is nonzero at every initial condition `y₀ ∈ vanDerPolTrainingBox` for
all `a : ℝ`. -/
theorem vanDerPolField_ne_zero_of_mem_trainingBox (a : ℝ) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ vanDerPolTrainingBox) : vanDerPolField a y₀ ≠ 0 := by
  rw [ne_eq, vanDerPolField_eq_zero_iff]
  intro h0
  have hu0 : y₀.ofLp 0 = 0 := by simp [h0]
  linarith [hy₀.1.2]

/-- Odd reflection symmetry `vanDerPolField a (-y) = -vanDerPolField a y` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem vanDerPolField_neg (a : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField a (-y) = -vanDerPolField a y := by
  refine ext_euclideanSpace_fin2 (by simp) ?_
  simp only [vanDerPolField_ofLp_one, PiLp.neg_apply, even_two.neg_pow]; ring

/-- Odd orbit symmetry of the Van der Pol system: `y` solves `y'(t) = vanDerPolField a (y t)` if
and only if `s ↦ -y s` solves `(-y)'(t) = vanDerPolField a (-y t)`. -/
theorem hasDerivAt_neg_vanDerPolField_iff {a : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)} :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -y s) (vanDerPolField a (-y t)) t) ↔
      ∀ t : ℝ, HasDerivAt y (vanDerPolField a (y t)) t := by
  refine forall_congr' fun t ↦ ?_
  rw [vanDerPolField_neg]
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.fun_neg, fun h ↦ h.fun_neg⟩

/-- Negation maps initial conditions in `vanDerPolTrainingBox` (`(-4, -3) × (0, 2)`) bijectively
onto `vanDerPolSymmTestBox` (`(3, 4) × (-2, 0)`). -/
theorem vanDerPol_neg_mem_symmTestBox_iff (y₀ : EuclideanSpace ℝ (Fin 2)) :
    -y₀ ∈ vanDerPolSymmTestBox ↔ y₀ ∈ vanDerPolTrainingBox := by
  simp only [mem_vanDerPolSymmTestBox_iff, mem_vanDerPolTrainingBox_iff, PiLp.neg_apply, mem_Ioo]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Along any Van der Pol trajectory `y'(t) = vanDerPolField a (y t)` with `y 0 = y₀`, the
3rd-order autonomous Taylor integrator achieves `O(h ^ 4)` local truncation error as `h → 0`. -/
theorem isBigO_autonomousTaylorStep_vanDerPolField {a : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ t : ℝ, HasDerivAt y (vanDerPolField a (y t)) t) (hy0 : y 0 = y₀) :
    (fun h : ℝ ↦ ODE.autonomousTaylorStep (vanDerPolField a) 3 y₀ h - y h) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 4 :=
  ODE.isBigO_autonomousTaylorStep_sub_of_hasDerivAt
    ((contDiff_vanDerPolField a).of_le le_top) hy hy0

/-- Along any Van der Pol trajectory `y'(t) = vanDerPolField a (y t)` with `y 0 = y₀`, the
3rd-order autonomous Taylor integrator identically annihilates `taylorOrderRegularizer 3`. -/
theorem taylorOrderRegularizer_autonomousTaylorStep_vanDerPolField {a : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ t : ℝ, HasDerivAt y (vanDerPolField a (y t)) t) (hy0 : y 0 = y₀) :
    taylorOrderRegularizer 3 y (fun h z ↦ ODE.autonomousTaylorStep (vanDerPolField a) 3 z h) y₀ =
      0 := by
  have hΦ_cd : ContDiffAt ℝ 3 (ODE.autonomousTaylorStep (vanDerPolField a) 3 y₀) 0 :=
    (ODE.contDiff_autonomousTaylorStep (vanDerPolField a) 3 y₀).contDiffAt
  rw [taylorOrderRegularizer_surrogate_eq ((contDiff_vanDerPolField a).of_le le_top) hy hy0 hΦ_cd
    le_rfl]
  simp [taylorOrderRegularizer_apply]

/-- Explicit non-constant periodic orbit `(cos t, -sin t)` of `vanDerPolField 0`, witnessing
non-vacuity of the global Van der Pol trajectory and 3rd-order Taylor accuracy theorems. -/
theorem exists_nonconst_orbit_vanDerPolField :
    ∃ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (y₀ : EuclideanSpace ℝ (Fin 2)),
      y 0 = y₀ ∧ y (Real.pi / 2) ≠ y₀ ∧
        (∀ t : ℝ, HasDerivAt y (vanDerPolField 0 (y t)) t) ∧
        ((fun h : ℝ ↦ ODE.autonomousTaylorStep (vanDerPolField 0) 3 y₀ h - y h) =O[𝓝 0]
          fun h : ℝ ↦ h ^ 4) ∧
        taylorOrderRegularizer 3 y
          (fun h z ↦ ODE.autonomousTaylorStep (vanDerPolField 0) 3 z h) y₀ = 0 := by
  let y : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, -Real.sin t]
  have hy : ∀ t : ℝ, HasDerivAt y (vanDerPolField 0 (y t)) t :=
    forall_hasDerivAt_vanDerPolField_iff.mpr fun t ↦ ⟨Real.hasDerivAt_cos t, by
      simpa using (Real.hasDerivAt_sin t).fun_neg⟩
  refine ⟨y, y 0, rfl, fun heq ↦ ?_, hy, isBigO_autonomousTaylorStep_vanDerPolField hy rfl,
    taylorOrderRegularizer_autonomousTaylorStep_vanDerPolField hy rfl⟩
  have h0 : (y (Real.pi / 2)).ofLp 0 = (y 0).ofLp 0 := congrArg (fun z ↦ z.ofLp 0) heq
  simp [y] at h0
end VanDerPol

/-! ### Section 4.4 & SM2: The Brusselator, Equilibrium, and Out-of-Distribution Boundary -/
section Brusselator

/-- Autonomous planar vector field of the Brusselator reaction-diffusion kinetics on
`EuclideanSpace ℝ (Fin 2)` with parameters `a b : ℝ`, mapping `y = (u, v)` to
`(1 - (b + 1) * u + a * u ^ 2 * v, b * u - a * u ^ 2 * v)`. -/
noncomputable def brusselatorField (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![1 - (b + 1) * y.ofLp 0 + a * (y.ofLp 0) ^ 2 * y.ofLp 1,
      b * y.ofLp 0 - a * (y.ofLp 0) ^ 2 * y.ofLp 1]

lemma brusselatorField_def (a b : ℝ) :
    brusselatorField a b = fun y : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![1 - (b + 1) * y.ofLp 0 + a * (y.ofLp 0) ^ 2 * y.ofLp 1,
          b * y.ofLp 0 - a * (y.ofLp 0) ^ 2 * y.ofLp 1] := rfl
@[simp, grind =] lemma brusselatorField_ofLp_zero (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (brusselatorField a b y).ofLp 0 =
      1 - (b + 1) * y.ofLp 0 + a * (y.ofLp 0) ^ 2 * y.ofLp 1 := rfl
@[simp, grind =] lemma brusselatorField_ofLp_one (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (brusselatorField a b y).ofLp 1 = b * y.ofLp 0 - a * (y.ofLp 0) ^ 2 * y.ofLp 1 := rfl

/-- Steady-state equilibrium vector `(1, b / a)` of `brusselatorField a b` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def brusselatorEquilibrium (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, b / a]

lemma brusselatorEquilibrium_def (a b : ℝ) :
    brusselatorEquilibrium a b = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, b / a] := rfl
@[simp, grind =] lemma brusselatorEquilibrium_ofLp_zero (a b : ℝ) :
    (brusselatorEquilibrium a b).ofLp 0 = 1 := rfl
@[simp, grind =] lemma brusselatorEquilibrium_ofLp_one (a b : ℝ) :
    (brusselatorEquilibrium a b).ofLp 1 = b / a := rfl

/-- Planar box `{y | y.ofLp 0 ∈ (3 / 2, 3) ∧ y.ofLp 1 ∈ (2, 3)}` of Brusselator training initial
conditions in `EuclideanSpace ℝ (Fin 2)`. -/
def brusselatorTrainingBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Ioo (3 / 2 : ℝ) 3 ∧ y.ofLp 1 ∈ Ioo (2 : ℝ) 3}

lemma brusselatorTrainingBox_def :
    brusselatorTrainingBox =
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp 0 ∈ Ioo (3 / 2 : ℝ) 3 ∧ y.ofLp 1 ∈ Ioo (2 : ℝ) 3} := rfl
@[simp, grind =] lemma mem_brusselatorTrainingBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ brusselatorTrainingBox ↔ y.ofLp 0 ∈ Ioo (3 / 2 : ℝ) 3 ∧ y.ofLp 1 ∈ Ioo (2 : ℝ) 3 := Iff.rfl

/-- Lower-concentration planar box `{y | y.ofLp 0 ∈ (1 / 2, 1) ∧ y.ofLp 1 ∈ (1, 2)}` in
`EuclideanSpace ℝ (Fin 2)` adjacent to the Brusselator equilibrium line `y.ofLp 0 = 1`. -/
def brusselatorLowerTestBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y : EuclideanSpace ℝ (Fin 2) | y.ofLp 0 ∈ Ioo (1 / 2 : ℝ) 1 ∧ y.ofLp 1 ∈ Ioo (1 : ℝ) 2}

lemma brusselatorLowerTestBox_def :
    brusselatorLowerTestBox =
      {y : EuclideanSpace ℝ (Fin 2) |
        y.ofLp 0 ∈ Ioo (1 / 2 : ℝ) 1 ∧ y.ofLp 1 ∈ Ioo (1 : ℝ) 2} := rfl
@[simp, grind =] lemma mem_brusselatorLowerTestBox_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ brusselatorLowerTestBox ↔ y.ofLp 0 ∈ Ioo (1 / 2 : ℝ) 1 ∧ y.ofLp 1 ∈ Ioo (1 : ℝ) 2 :=
  Iff.rfl

/-- Coordinate derivative equivalence for the planar Brusselator system on `ℝ`. -/
theorem forall_hasDerivAt_brusselatorField_iff {a b : ℝ} {u v : ℝ → ℝ} :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u s, v s])
        (brusselatorField a b ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![u t, v t])) t) ↔
      ∀ t : ℝ, HasDerivAt u (1 - (b + 1) * u t + a * (u t) ^ 2 * v t) t ∧
        HasDerivAt v (b * u t - a * (u t) ^ 2 * v t) t :=
  forall_congr' fun _ ↦ hasDerivAt_euclideanSpace_fin2_iff

/-- `brusselatorField a b` is `C^∞` (`ContDiff ℝ ⊤`) on `EuclideanSpace ℝ (Fin 2)` for all
`a b : ℝ`. -/
theorem contDiff_brusselatorField (a b : ℝ) : ContDiff ℝ ⊤ (brusselatorField a b) := by
  rw [brusselatorField_def]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  have h0 := contDiff_ofLp_coord (d := 2) 0
  have h1 := contDiff_ofLp_coord (d := 2) 1
  fin_cases i
  · exact (contDiff_const.sub (contDiff_const.mul h0)).add
      ((contDiff_const.mul (h0.pow 2)).mul h1)
  · exact (contDiff_const.mul h0).sub ((contDiff_const.mul (h0.pow 2)).mul h1)

/-- Total-concentration rate identity for the Brusselator: the cubic autocatalytic terms cancel
identically upon summing the two reactant rates, yielding `(u + v)' = 1 - u`. -/
theorem brusselatorField_add_ofLp (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (brusselatorField a b y).ofLp 0 + (brusselatorField a b y).ofLp 1 = 1 - y.ofLp 0 := by
  rw [brusselatorField_ofLp_zero, brusselatorField_ofLp_one]; ring

/-- Unique steady-state equilibrium characterization for the Brusselator when `a ≠ 0`:
`brusselatorField a b y = 0` holds if and only if `y.ofLp 0 = 1` and `y.ofLp 1 = b / a`. -/
theorem brusselatorField_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorField a b y = 0 ↔ y.ofLp 0 = 1 ∧ y.ofLp 1 = b / a := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · have h0 : (brusselatorField a b y).ofLp 0 = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    have h1 : (brusselatorField a b y).ofLp 1 = 0 := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
    have hsum := brusselatorField_add_ofLp a b y
    rw [h0, h1, add_zero] at hsum
    have hu : y.ofLp 0 = 1 := by linarith
    rw [brusselatorField_ofLp_one, hu, one_pow, mul_one, mul_one, sub_eq_zero] at h1
    exact ⟨hu, eq_div_of_mul_eq ha (by linarith)⟩
  · refine ext_euclideanSpace_fin2 ?_ ?_ <;>
      · simp only [brusselatorField_ofLp_zero, brusselatorField_ofLp_one, hu, hv, PiLp.zero_apply]
        field_simp [ha]; ring

/-- Vector-equality form of the unique Brusselator equilibrium (`a ≠ 0`):
`brusselatorField a b y = 0 ↔ y = brusselatorEquilibrium a b`. -/
theorem brusselatorField_eq_zero_iff_eq_brusselatorEquilibrium {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    brusselatorField a b y = 0 ↔ y = brusselatorEquilibrium a b := by
  rw [brusselatorField_eq_zero_iff ha b y]
  exact ⟨fun ⟨h0, h1⟩ ↦ ext_euclideanSpace_fin2 h0 h1, fun h ↦ ⟨by simp [h], by simp [h]⟩⟩

/-- Sharpness of `a ≠ 0` in `brusselatorField_eq_zero_iff`: at `a = 0` and `b = 0`, distinct
states `(1, 0)` and `(1, 1)` both annihilate `brusselatorField 0 0`. -/
theorem exists_ne_brusselatorField_zero_eq_zero :
    ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
      y₁ ≠ y₂ ∧ brusselatorField 0 0 y₁ = 0 ∧ brusselatorField 0 0 y₂ = 0 := by
  let y₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let y₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  refine ⟨y₁, y₂, fun heq ↦ ?_, ext_euclideanSpace_fin2 (by simp [y₁]) (by simp [y₁]),
    ext_euclideanSpace_fin2 (by simp [y₂]) (by simp [y₂])⟩
  have h1 : y₁.ofLp 1 = y₂.ofLp 1 := congrArg (fun z ↦ z.ofLp 1) heq
  norm_num [y₁, y₂] at h1

/-- For `a = 1` and every `b : ℝ`, `brusselatorField 1 b y₀` is nonzero throughout
`brusselatorTrainingBox` (`(3 / 2, 3) × (2, 3)`). -/
theorem brusselatorField_ne_zero_of_mem_trainingBox (b : ℝ) {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ brusselatorTrainingBox) : brusselatorField 1 b y₀ ≠ 0 := by
  rw [ne_eq, brusselatorField_eq_zero_iff one_ne_zero b y₀]
  rintro ⟨hu1, _⟩; linarith [hy₀.1.1]

/-- For `a = 1` and `b ∈ (1, 2)`, the steady-state equilibrium `brusselatorEquilibrium 1 b = (1, b)`
annihilates `brusselatorField 1 b`, lies strictly outside `closure brusselatorTrainingBox`, and lies
on `frontier brusselatorLowerTestBox`. -/
theorem brusselatorEquilibrium_mem_frontier_lowerTestBox {b : ℝ} (hb : b ∈ Ioo (1 : ℝ) 2) :
    brusselatorField 1 b (brusselatorEquilibrium 1 b) = 0 ∧
      brusselatorEquilibrium 1 b ∉ closure brusselatorTrainingBox ∧
      brusselatorEquilibrium 1 b ∈ frontier brusselatorLowerTestBox := by
  refine ⟨(brusselatorField_eq_zero_iff_eq_brusselatorEquilibrium one_ne_zero b _).mpr rfl, ?_, ?_⟩
  · intro hcl
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | (3 / 2 : ℝ) ≤ y.ofLp 0} :=
      isClosed_le continuous_const (coordCLM 2 0).continuous
    have hle : (3 / 2 : ℝ) ≤ (brusselatorEquilibrium 1 b).ofLp 0 :=
      closure_minimal (s := brusselatorTrainingBox) (fun _ hy ↦ hy.1.1.le) hclosed hcl
    rw [brusselatorEquilibrium_ofLp_zero] at hle; norm_num at hle
  · rw [frontier, Set.mem_sdiff]
    refine ⟨?_, fun hint ↦ ?_⟩
    · let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 - ((n : ℝ) + 3)⁻¹, b]
      have hmem : ∀ n : ℕ, seq n ∈ brusselatorLowerTestBox := fun n ↦ by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hinv_pos : (0 : ℝ) < ((n : ℝ) + 3)⁻¹ := inv_pos.mpr (by linarith)
        have hinv_lt : ((n : ℝ) + 3)⁻¹ < 1 / 2 := by
          rw [one_div]; exact inv_strictAnti₀ zero_lt_two (by linarith)
        have h0_val : (seq n).ofLp 0 = 1 - ((n : ℝ) + 3)⁻¹ := rfl
        have h1_val : (seq n).ofLp 1 = b := rfl
        exact ⟨⟨by rw [h0_val]; linarith, by rw [h0_val]; linarith⟩, by rwa [h1_val]⟩
      have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend_pi : Tendsto (fun n : ℕ ↦ ![1 - ((n : ℝ) + 3)⁻¹, b]) atTop (𝓝 ![1, b / 1]) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · simpa using tendsto_const_nhds.sub htend_inv
        · simp [div_one]
      exact mem_closure_of_tendsto
        (((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.tendsto _).comp htend_pi)
        (Eventually.of_forall hmem)
    · have hlt : (brusselatorEquilibrium 1 b).ofLp 0 < 1 := (interior_subset hint).1.2
      rw [brusselatorEquilibrium_ofLp_zero] at hlt; exact lt_irrefl 1 hlt

/-- Along any Brusselator trajectory `y'(t) = brusselatorField a b (y t)` with `y 0 = y₀`, the
3rd-order autonomous Taylor integrator achieves `O(h ^ 4)` local truncation error as `h → 0`. -/
theorem isBigO_autonomousTaylorStep_brusselatorField {a b : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ t : ℝ, HasDerivAt y (brusselatorField a b (y t)) t) (hy0 : y 0 = y₀) :
    (fun h : ℝ ↦ ODE.autonomousTaylorStep (brusselatorField a b) 3 y₀ h - y h) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 4 :=
  ODE.isBigO_autonomousTaylorStep_sub_of_hasDerivAt
    ((contDiff_brusselatorField a b).of_le le_top) hy hy0

/-- Along any Brusselator trajectory `y'(t) = brusselatorField a b (y t)` with `y 0 = y₀`, the
3rd-order autonomous Taylor integrator identically annihilates `taylorOrderRegularizer 3`. -/
theorem taylorOrderRegularizer_autonomousTaylorStep_brusselatorField {a b : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 2)} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy : ∀ t : ℝ, HasDerivAt y (brusselatorField a b (y t)) t) (hy0 : y 0 = y₀) :
    taylorOrderRegularizer 3 y
      (fun h z ↦ ODE.autonomousTaylorStep (brusselatorField a b) 3 z h) y₀ = 0 := by
  have hΦ_cd : ContDiffAt ℝ 3 (ODE.autonomousTaylorStep (brusselatorField a b) 3 y₀) 0 :=
    (ODE.contDiff_autonomousTaylorStep (brusselatorField a b) 3 y₀).contDiffAt
  rw [taylorOrderRegularizer_surrogate_eq ((contDiff_brusselatorField a b).of_le le_top) hy hy0
    hΦ_cd le_rfl]
  simp [taylorOrderRegularizer_apply]

/-- Explicit non-constant global Brusselator trajectory `(1 + exp (-t), 0)` for `a = 0, b = 0`,
witnessing non-vacuity of the Brusselator 3rd-order Taylor accuracy theorems. -/
theorem exists_nonconst_orbit_brusselatorField :
    ∃ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (y₀ : EuclideanSpace ℝ (Fin 2)),
      y 0 = y₀ ∧ y 1 ≠ y₀ ∧
        (∀ t : ℝ, HasDerivAt y (brusselatorField 0 0 (y t)) t) ∧
        ((fun h : ℝ ↦ ODE.autonomousTaylorStep (brusselatorField 0 0) 3 y₀ h - y h) =O[𝓝 0]
          fun h : ℝ ↦ h ^ 4) ∧
        taylorOrderRegularizer 3 y
          (fun h z ↦ ODE.autonomousTaylorStep (brusselatorField 0 0) 3 z h) y₀ = 0 := by
  let y : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 + Real.exp (-t), 0]
  have hy : ∀ t : ℝ, HasDerivAt y (brusselatorField 0 0 (y t)) t :=
    forall_hasDerivAt_brusselatorField_iff.mpr fun t ↦ ⟨by
      have hd := ((hasDerivAt_id t).fun_neg.exp).const_add 1
      refine hd.congr_deriv ?_; dsimp only [id]; ring,
      by simpa using hasDerivAt_const t (0 : ℝ)⟩
  refine ⟨y, y 0, rfl, fun heq ↦ ?_, hy, isBigO_autonomousTaylorStep_brusselatorField hy rfl,
    taylorOrderRegularizer_autonomousTaylorStep_brusselatorField hy rfl⟩
  have h0 : (y 1).ofLp 0 = (y 0).ofLp 0 := congrArg (fun z ↦ z.ofLp 0) heq
  simp [y] at h0
end Brusselator

end Papers.arxiv_2105_01303
