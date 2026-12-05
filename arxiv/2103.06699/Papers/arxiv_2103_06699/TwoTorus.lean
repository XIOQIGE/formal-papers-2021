module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06699.DMatrix

import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Two-Torus Group Metric, Planar Periodicity, Discrete Liftings, and Wedges

This module formalizes in Lean under standard Lean axioms the geometric and topological setup of
Subsection 3.2 of A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded solutions to a system of
coupled asymmetric oscillators at resonance* (`arXiv:2103.06699v1`).

## Main declarations

- `Papers.«arxiv-2103.06699».TwoTorus`, `toTwoTorus`, `repTwoTorus`: the two-torus `(ℝ / 2πℤ)²`
  with its `L²` product group metric, covering projection, minimal-norm lifts, and `[0, 2π)²`
  section (`\label{eq-metriche}`).
- `Papers.«arxiv-2103.06699».IsPlanarTwoPiPeriodic`: coordinatewise `2π`-periodicity on `ℝ²`.
- `Papers.«arxiv-2103.06699».asymptoticDiscreteLift`, `asymptoticDiscreteMap`,
  `asymptoticDiscreteMap_toTwoTorus`, `continuousOn_asymptoticDiscreteMap`: lifted and projected
  asymptotic torus maps (`\label{eq-mappa}`).
- `Papers.«arxiv-2103.06699».torusWedge`, `coveringWedge`, `image_coveringWedge_eq_torusWedge`:
  radial-angular torus and covering wedges (`\label{eq-definsiemeE}`).

## Source correspondence

- Equation (3.5) (`\label{eq-mappa}`): `asymptoticDiscreteLift`, `asymptoticDiscreteMap`,
  `asymptoticDiscreteMap_toTwoTorus`.
- Equation (3.6) (`\label{eq-metriche}`): `TwoTorus`, `norm_toTwoTorus_sub_eq_sqrt`,
  `norm_toTwoTorus_apply_sub_eq_abs_iff`, `exists_lift_toTwoTorus_norm_eq`.
- Equation (3.7) (`\label{eq-definsiemeE}`): `torusWedge`, `coveringWedge`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_06699

open Matrix

/-! ### 1. Two-torus `TwoTorus` and group metric -/

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The two-dimensional torus `𝕋² = (ℝ / 2πℤ)²` equipped with the `L²` product group metric. -/
abbrev TwoTorus : Type := PiLp 2 (fun _ : Fin 2 ↦ AddCircle (2 * Real.pi))

/-- Canonical covering projection `ℝ² → 𝕋²` reducing each coordinate modulo `2 * Real.pi`. -/
noncomputable def toTwoTorus (θ : EuclideanSpace ℝ (Fin 2)) : TwoTorus :=
  WithLp.toLp 2 fun i ↦ (θ i : AddCircle (2 * Real.pi))

/-- Definitional expansion of `toTwoTorus`. -/
theorem toTwoTorus_def (θ : EuclideanSpace ℝ (Fin 2)) :
    toTwoTorus θ = WithLp.toLp 2 fun i ↦ (θ i : AddCircle (2 * Real.pi)) := by
  rfl

@[simp, grind =]
theorem toTwoTorus_apply (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    toTwoTorus θ i = (θ i : AddCircle (2 * Real.pi)) := by
  rfl

/-- `toTwoTorus` maps the origin of `ℝ²` to the zero element of `TwoTorus`. -/
@[simp]
theorem toTwoTorus_zero : toTwoTorus 0 = 0 := by
  ext i
  simp

/-- `toTwoTorus` is additive. -/
theorem toTwoTorus_add (θ u : EuclideanSpace ℝ (Fin 2)) :
    toTwoTorus (θ + u) = toTwoTorus θ + toTwoTorus u := by
  ext i
  simp

/-- `toTwoTorus` commutes with negation. -/
theorem toTwoTorus_neg (θ : EuclideanSpace ℝ (Fin 2)) :
    toTwoTorus (-θ) = -toTwoTorus θ := by
  ext i
  simp

/-- `toTwoTorus` commutes with subtraction. -/
theorem toTwoTorus_sub (θ u : EuclideanSpace ℝ (Fin 2)) :
    toTwoTorus (θ - u) = toTwoTorus θ - toTwoTorus u := by
  ext i
  simp

/-- Continuity of the covering projection `toTwoTorus : ℝ² → 𝕋²`. -/
theorem continuous_toTwoTorus : Continuous toTwoTorus := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

/-- Adding integer multiples of `2 * Real.pi` to each coordinate leaves `toTwoTorus` unchanged. -/
theorem toTwoTorus_add_two_pi_int_mul (θ : EuclideanSpace ℝ (Fin 2)) (n : Fin 2 → ℤ) :
    toTwoTorus (WithLp.toLp 2 fun i ↦ θ i + 2 * Real.pi * (n i : ℝ)) = toTwoTorus θ := by
  ext i
  simp only [toTwoTorus_apply, AddCircle.coe_add]
  have hper : ((2 * Real.pi * (n i : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [mul_comm (2 * Real.pi) (n i : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero]
  rw [hper, add_zero]

/-- Explicit `L²` formula for the group distance on `TwoTorus`. -/
theorem norm_toTwoTorus_sub_eq_sqrt (θbar ubar : TwoTorus) :
    ‖θbar - ubar‖ = Real.sqrt (‖θbar 0 - ubar 0‖ ^ 2 + ‖θbar 1 - ubar 1‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp

/-- The torus norm of `toTwoTorus u` never exceeds the Euclidean norm of `u`. -/
theorem norm_toTwoTorus_le (u : EuclideanSpace ℝ (Fin 2)) :
    ‖toTwoTorus u‖ ≤ ‖u‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [toTwoTorus_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) QuotientAddGroup.norm_mk_le_norm 2

/-- `toTwoTorus` is `1`-Lipschitz with respect to the Euclidean metric and torus group metric. -/
theorem norm_toTwoTorus_sub_le (u ω : EuclideanSpace ℝ (Fin 2)) :
    ‖toTwoTorus u - toTwoTorus ω‖ ≤ ‖u - ω‖ := by
  rw [← toTwoTorus_sub]
  exact norm_toTwoTorus_le (u - ω)

/-- On each coordinate circle `AddCircle (2 * Real.pi)`, the quotient distance agrees with the
Euclidean distance `|θ i - u i|` if and only if `|θ i - u i| ≤ Real.pi`. -/
theorem norm_toTwoTorus_apply_sub_eq_abs_iff (θ u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ‖(θ i : AddCircle (2 * Real.pi)) - (u i : AddCircle (2 * Real.pi))‖ = |θ i - u i| ↔
      |θ i - u i| ≤ Real.pi := by
  rw [← AddCircle.coe_sub, AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne']
  have hpi : |2 * Real.pi| / 2 = Real.pi := by
    rw [abs_of_pos Real.two_pi_pos]
    ring
  rw [hpi]

/-- The torus distance `‖toTwoTorus θ - toTwoTorus u‖` equals the Euclidean distance `‖θ - u‖`
if and only if both coordinate differences lie in `[-Real.pi, Real.pi]`. -/
theorem norm_toTwoTorus_sub_eq_norm_sub_iff (θ u : EuclideanSpace ℝ (Fin 2)) :
    ‖toTwoTorus θ - toTwoTorus u‖ = ‖θ - u‖ ↔
      |θ 0 - u 0| ≤ Real.pi ∧ |θ 1 - u 1| ≤ Real.pi := by
  have hle0 :
      ‖(θ 0 : AddCircle (2 * Real.pi)) - (u 0 : AddCircle (2 * Real.pi))‖ ≤ |θ 0 - u 0| := by
    rw [← AddCircle.coe_sub, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  have hle1 :
      ‖(θ 1 : AddCircle (2 * Real.pi)) - (u 1 : AddCircle (2 * Real.pi))‖ ≤ |θ 1 - u 1| := by
    rw [← AddCircle.coe_sub, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  have hsq0 :
      ‖(θ 0 : AddCircle (2 * Real.pi)) - (u 0 : AddCircle (2 * Real.pi))‖ ^ 2 ≤
        |θ 0 - u 0| ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle0 2
  have hsq1 :
      ‖(θ 1 : AddCircle (2 * Real.pi)) - (u 1 : AddCircle (2 * Real.pi))‖ ^ 2 ≤
        |θ 1 - u 1| ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle1 2
  constructor
  · intro h
    have hsq : ‖toTwoTorus θ - toTwoTorus u‖ ^ 2 = ‖θ - u‖ ^ 2 := by rw [h]
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two] at hsq
    simp only [PiLp.sub_apply, toTwoTorus_apply, Real.norm_eq_abs] at hsq
    have heq0_sq :
        ‖(θ 0 : AddCircle (2 * Real.pi)) - (u 0 : AddCircle (2 * Real.pi))‖ ^ 2 =
          |θ 0 - u 0| ^ 2 := by linarith
    have heq1_sq :
        ‖(θ 1 : AddCircle (2 * Real.pi)) - (u 1 : AddCircle (2 * Real.pi))‖ ^ 2 =
          |θ 1 - u 1| ^ 2 := by linarith
    have heq0 :
        ‖(θ 0 : AddCircle (2 * Real.pi)) - (u 0 : AddCircle (2 * Real.pi))‖ = |θ 0 - u 0| :=
      (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp heq0_sq
    have heq1 :
        ‖(θ 1 : AddCircle (2 * Real.pi)) - (u 1 : AddCircle (2 * Real.pi))‖ = |θ 1 - u 1| :=
      (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp heq1_sq
    exact ⟨(norm_toTwoTorus_apply_sub_eq_abs_iff θ u 0).mp heq0,
      (norm_toTwoTorus_apply_sub_eq_abs_iff θ u 1).mp heq1⟩
  · rintro ⟨h0, h1⟩
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, toTwoTorus_apply, Real.norm_eq_abs]
    rw [(norm_toTwoTorus_apply_sub_eq_abs_iff θ u 0).mpr h0,
      (norm_toTwoTorus_apply_sub_eq_abs_iff θ u 1).mpr h1]

/-- Minimal-norm covering lift: for every `θbar : TwoTorus` and basepoint `ω : ℝ²`, there exists a
covering representative `θ : ℝ²` projecting to `θbar` whose coordinates lie within `Real.pi` of `ω`
and whose Euclidean distance `‖θ - ω‖` equals the torus distance `‖θbar - toTwoTorus ω‖`. -/
theorem exists_lift_toTwoTorus_norm_eq
    (θbar : TwoTorus) (ω : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : EuclideanSpace ℝ (Fin 2),
      toTwoTorus θ = θbar ∧
      (∀ i : Fin 2, |θ i - ω i| ≤ Real.pi) ∧
      ‖θ - ω‖ = ‖θbar - toTwoTorus ω‖ := by
  let d : Fin 2 → ℝ := fun i ↦
    (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θbar i - (ω i : AddCircle (2 * Real.pi))) : ℝ)
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ ω i + d i
  have hproj : toTwoTorus θ = θbar := by
    ext i
    simp only [θ, d, toTwoTorus_apply, AddCircle.coe_add, AddCircle.coe_equivIco]
    abel
  have habs : ∀ i : Fin 2, |θ i - ω i| ≤ Real.pi := by
    intro i
    have hsub : θ i - ω i = d i := by simp [θ]
    have hmem :=
      (AddCircle.equivIco (2 * Real.pi) (-Real.pi) (θbar i - (ω i : AddCircle (2 * Real.pi)))).2
    rw [hsub]
    exact abs_le.mpr ⟨hmem.1, by linarith [hmem.2]⟩
  refine ⟨θ, hproj, habs, ?_⟩
  rw [← hproj]
  exact ((norm_toTwoTorus_sub_eq_norm_sub_iff θ ω).mpr ⟨habs 0, habs 1⟩).symm

/-! ### 2. Planar `2π`-periodicity and discrete torus map -/

/-- A function `g` on `EuclideanSpace ℝ (Fin 2)` is planar `2π`-periodic if it is invariant under
shifts by `2 * Real.pi` along both standard basis vectors. -/
def IsPlanarTwoPiPeriodic {α : Type*} (g : EuclideanSpace ℝ (Fin 2) → α) : Prop :=
  (∀ θ, g (θ + (2 * Real.pi) • EuclideanSpace.single 0 1) = g θ) ∧
    (∀ θ, g (θ + (2 * Real.pi) • EuclideanSpace.single 1 1) = g θ)

/-- Definitional expansion of `IsPlanarTwoPiPeriodic`. -/
theorem isPlanarTwoPiPeriodic_def {α : Type*} (g : EuclideanSpace ℝ (Fin 2) → α) :
    IsPlanarTwoPiPeriodic g =
      ((∀ θ, g (θ + (2 * Real.pi) • EuclideanSpace.single 0 1) = g θ) ∧
        (∀ θ, g (θ + (2 * Real.pi) • EuclideanSpace.single 1 1) = g θ)) := by
  rfl

@[simp, grind =]
theorem isPlanarTwoPiPeriodic_iff {α : Type*} {g : EuclideanSpace ℝ (Fin 2) → α} :
    IsPlanarTwoPiPeriodic g ↔
      (∀ θ, g (θ + (2 * Real.pi) • EuclideanSpace.single 0 1) = g θ) ∧
        (∀ θ, g (θ + (2 * Real.pi) • EuclideanSpace.single 1 1) = g θ) := by
  rfl

/-- Pointwise negation preserves `IsPlanarTwoPiPeriodic`. -/
theorem IsPlanarTwoPiPeriodic.neg {α : Type*} [Neg α]
    {g : EuclideanSpace ℝ (Fin 2) → α} (hg : IsPlanarTwoPiPeriodic g) :
    IsPlanarTwoPiPeriodic (-g) :=
  ⟨fun θ ↦ congrArg Neg.neg (hg.1 θ), fun θ ↦ congrArg Neg.neg (hg.2 θ)⟩

private lemma shift_nat_mul_two_pi_eq {α : Type*}
    {g : EuclideanSpace ℝ (Fin 2) → α} {e : EuclideanSpace ℝ (Fin 2)}
    (hstep : ∀ θ, g (θ + (2 * Real.pi) • e) = g θ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ∀ m : ℕ, g (θ + (2 * Real.pi * (m : ℝ)) • e) = g θ
  | 0 => by simp
  | m + 1 => by
    have hsplit :
        θ + (2 * Real.pi * ((m + 1 : ℕ) : ℝ)) • e =
          (θ + (2 * Real.pi * (m : ℝ)) • e) + (2 * Real.pi) • e := by
      push_cast
      rw [mul_add, mul_one, add_smul, add_assoc]
    rw [hsplit, hstep, shift_nat_mul_two_pi_eq hstep θ m]

private lemma shift_int_mul_two_pi_eq {α : Type*}
    {g : EuclideanSpace ℝ (Fin 2) → α} {e : EuclideanSpace ℝ (Fin 2)}
    (hstep : ∀ θ, g (θ + (2 * Real.pi) • e) = g θ)
    (θ : EuclideanSpace ℝ (Fin 2)) (k : ℤ) :
    g (θ + (2 * Real.pi * (k : ℝ)) • e) = g θ := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using shift_nat_mul_two_pi_eq hstep θ m
  · have hcancel :
        (θ + (2 * Real.pi * ((-m : ℤ) : ℝ)) • e) + (2 * Real.pi * (m : ℝ)) • e = θ := by
      push_cast
      rw [add_assoc, ← add_smul]
      simp
    rw [← shift_nat_mul_two_pi_eq hstep (θ + (2 * Real.pi * ((-m : ℤ) : ℝ)) • e) m, hcancel]

/-- A planar `2π`-periodic function is invariant under arbitrary integer-lattice shifts in
`2π ℤ²`. -/
theorem IsPlanarTwoPiPeriodic.add_int_mul_two_pi {α : Type*}
    {g : EuclideanSpace ℝ (Fin 2) → α} (hg : IsPlanarTwoPiPeriodic g)
    (θ : EuclideanSpace ℝ (Fin 2)) (n : Fin 2 → ℤ) :
    g (WithLp.toLp 2 fun i ↦ θ i + 2 * Real.pi * (n i : ℝ)) = g θ := by
  have hvec :
      (WithLp.toLp 2 fun i ↦ θ i + 2 * Real.pi * (n i : ℝ)) =
        (θ + (2 * Real.pi * (n 0 : ℝ)) • EuclideanSpace.single 0 1) +
          (2 * Real.pi * (n 1 : ℝ)) • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  rw [hvec, shift_int_mul_two_pi_eq hg.2, shift_int_mul_two_pi_eq hg.1]

/-- Any planar `2π`-periodic function takes equal values on covering points projecting to the same
element of `TwoTorus`. -/
theorem IsPlanarTwoPiPeriodic.eq_of_toTwoTorus_eq {α : Type*}
    {g : EuclideanSpace ℝ (Fin 2) → α} (hg : IsPlanarTwoPiPeriodic g)
    {θ θ' : EuclideanSpace ℝ (Fin 2)} (h : toTwoTorus θ = toTwoTorus θ') :
    g θ = g θ' := by
  have hcoord : ∀ i : Fin 2, ∃ k : ℤ, θ i = θ' i + 2 * Real.pi * (k : ℝ) := by
    intro i
    have hi : (θ i : AddCircle (2 * Real.pi)) = (θ' i : AddCircle (2 * Real.pi)) := by
      simpa only [toTwoTorus_apply] using congrArg (fun x : TwoTorus ↦ x i) h
    have hzero : ((θ i - θ' i : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub, hi, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hzero
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul] at hk
    linarith
  choose n hn using hcoord
  have hθ : θ = WithLp.toLp 2 fun i ↦ θ' i + 2 * Real.pi * (n i : ℝ) := by
    ext i
    exact hn i
  rw [hθ]
  exact hg.add_int_mul_two_pi θ' n

/-- If `L` is planar `2π`-periodic, then its Jacobian `planarJacobian L` is also planar
`2π`-periodic. -/
theorem IsPlanarTwoPiPeriodic.planarJacobian
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hL : IsPlanarTwoPiPeriodic L) :
    IsPlanarTwoPiPeriodic (planarJacobian L) := by
  refine ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩
  · ext i j
    rw [planarJacobian_apply, ← fderiv_comp_add_right, funext hL.1, planarJacobian_apply]
  · ext i j
    rw [planarJacobian_apply, ← fderiv_comp_add_right, funext hL.2, planarJacobian_apply]

/-- Linearity of `planarJacobian` under negation of the planar vector field `L`. -/
@[simp]
theorem planarJacobian_neg
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    planarJacobian (-L) ω = -planarJacobian L ω := by
  ext i j
  simp [planarJacobian_apply, fderiv_neg]

/-- Canonical section `𝕋² → ℝ²` selecting coordinates in `[0, 2π)²`. -/
noncomputable def repTwoTorus (θbar : TwoTorus) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θbar i) : ℝ)

/-- Definitional expansion of `repTwoTorus`. -/
theorem repTwoTorus_def (θbar : TwoTorus) :
    repTwoTorus θbar = WithLp.toLp 2 fun i ↦ (AddCircle.equivIco (2 * Real.pi) 0 (θbar i) : ℝ) := by
  rfl

@[simp, grind =]
theorem repTwoTorus_apply (θbar : TwoTorus) (i : Fin 2) :
    repTwoTorus θbar i = (AddCircle.equivIco (2 * Real.pi) 0 (θbar i) : ℝ) := by
  rfl

/-- `repTwoTorus` is a right inverse to `toTwoTorus`. -/
@[simp]
theorem toTwoTorus_repTwoTorus (θbar : TwoTorus) :
    toTwoTorus (repTwoTorus θbar) = θbar := by
  ext i
  simp

/-- Covering-space lifting `(θ, r) ↦ (u, ρ)` on `ℝ² × ℝ²` with integer winding vector
`n : Fin 2 → ℤ`, resonance drift `L`, and higher-order remainders `G` and `F`. -/
noncomputable def asymptoticDiscreteLift
    (n : Fin 2 → ℤ)
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  let θ := p.1
  let r := p.2
  (WithLp.toLp 2 fun i ↦ θ i + 2 * Real.pi * (n i : ℝ) + L θ i / r i + G θ r i / r i,
   WithLp.toLp 2 fun i ↦ r i - planarJacobian L θ i i + F θ r i)

/-- Definitional expansion of `asymptoticDiscreteLift`. -/
theorem asymptoticDiscreteLift_def (n : Fin 2 → ℤ)
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    asymptoticDiscreteLift n L G F p =
      (WithLp.toLp 2 fun i ↦ p.1 i + 2 * Real.pi * (n i : ℝ) + L p.1 i / p.2 i +
          G p.1 p.2 i / p.2 i,
       WithLp.toLp 2 fun i ↦ p.2 i - planarJacobian L p.1 i i + F p.1 p.2 i) := by rfl

@[simp, grind =]
theorem asymptoticDiscreteLift_fst (n : Fin 2 → ℤ)
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (asymptoticDiscreteLift n L G F p).1 =
      WithLp.toLp 2 fun i ↦ p.1 i + 2 * Real.pi * (n i : ℝ) + L p.1 i / p.2 i +
        G p.1 p.2 i / p.2 i := by rfl

@[simp, grind =]
theorem asymptoticDiscreteLift_snd (n : Fin 2 → ℤ)
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (asymptoticDiscreteLift n L G F p).2 =
      WithLp.toLp 2 fun i ↦ p.2 i - planarJacobian L p.1 i i + F p.1 p.2 i := by rfl

/-- Projected discrete dynamical system on `TwoTorus × EuclideanSpace ℝ (Fin 2)` induced by `L`,
`G`, and `F`. -/
noncomputable def asymptoticDiscreteMap
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : TwoTorus × EuclideanSpace ℝ (Fin 2)) :
    TwoTorus × EuclideanSpace ℝ (Fin 2) :=
  let θ := repTwoTorus z.1
  let r := z.2
  (toTwoTorus (WithLp.toLp 2 fun i ↦ θ i + L θ i / r i + G θ r i / r i),
   WithLp.toLp 2 fun i ↦ r i - planarJacobian L θ i i + F θ r i)

/-- Definitional expansion of `asymptoticDiscreteMap`. -/
theorem asymptoticDiscreteMap_def (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : TwoTorus × EuclideanSpace ℝ (Fin 2)) :
    asymptoticDiscreteMap L G F z =
      (toTwoTorus (WithLp.toLp 2 fun i ↦ repTwoTorus z.1 i + L (repTwoTorus z.1) i / z.2 i +
          G (repTwoTorus z.1) z.2 i / z.2 i),
       WithLp.toLp 2 fun i ↦ z.2 i - planarJacobian L (repTwoTorus z.1) i i +
          F (repTwoTorus z.1) z.2 i) := by rfl

@[simp, grind =]
theorem asymptoticDiscreteMap_fst (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : TwoTorus × EuclideanSpace ℝ (Fin 2)) :
    (asymptoticDiscreteMap L G F z).1 =
      toTwoTorus (WithLp.toLp 2 fun i ↦ repTwoTorus z.1 i + L (repTwoTorus z.1) i / z.2 i +
        G (repTwoTorus z.1) z.2 i / z.2 i) := by rfl

@[simp, grind =]
theorem asymptoticDiscreteMap_snd (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : TwoTorus × EuclideanSpace ℝ (Fin 2)) :
    (asymptoticDiscreteMap L G F z).2 =
      WithLp.toLp 2 fun i ↦ z.2 i - planarJacobian L (repTwoTorus z.1) i i +
        F (repTwoTorus z.1) z.2 i := by rfl

/-- Under planar `2π`-periodicity of `L`, `G`, and `F`, every integer winding vector
`n : Fin 2 → ℤ` gives a valid covering lift `asymptoticDiscreteLift n L G F` of
`asymptoticDiscreteMap L G F`. -/
theorem asymptoticDiscreteMap_toTwoTorus
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r))
    (n : Fin 2 → ℤ) (θ r : EuclideanSpace ℝ (Fin 2)) :
    asymptoticDiscreteMap L G F (toTwoTorus θ, r) =
      (toTwoTorus (asymptoticDiscreteLift n L G F (θ, r)).1,
       (asymptoticDiscreteLift n L G F (θ, r)).2) := by
  have hrep : toTwoTorus (repTwoTorus (toTwoTorus θ)) = toTwoTorus θ :=
    toTwoTorus_repTwoTorus (toTwoTorus θ)
  have hL_eq : L (repTwoTorus (toTwoTorus θ)) = L θ :=
    hL_per.eq_of_toTwoTorus_eq hrep
  have hG_eq : G (repTwoTorus (toTwoTorus θ)) r = G θ r :=
    (hG_per r).eq_of_toTwoTorus_eq hrep
  have hF_eq : F (repTwoTorus (toTwoTorus θ)) r = F θ r :=
    (hF_per r).eq_of_toTwoTorus_eq hrep
  have hJ_eq : planarJacobian L (repTwoTorus (toTwoTorus θ)) = planarJacobian L θ :=
    hL_per.planarJacobian.eq_of_toTwoTorus_eq hrep
  refine Prod.ext ?_ ?_
  · ext i
    simp only [asymptoticDiscreteMap_fst, asymptoticDiscreteLift_fst, toTwoTorus_apply,
      hL_eq, hG_eq]
    have hθi : (repTwoTorus (toTwoTorus θ) i : AddCircle (2 * Real.pi)) =
        (θ i : AddCircle (2 * Real.pi)) := by
      simpa only [toTwoTorus_apply] using congrArg (fun x : TwoTorus ↦ x i) hrep
    have hper : ((2 * Real.pi * (n i : ℝ) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [mul_comm (2 * Real.pi) (n i : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero]
    simp only [AddCircle.coe_add, hper, add_zero]
    rw [hθi]
  · ext i
    simp only [asymptoticDiscreteMap_snd, asymptoticDiscreteLift_snd, PiLp.toLp_apply,
      hJ_eq, hF_eq]

private lemma exists_continuousAt_local_section (θbar₀ : TwoTorus) :
    ∃ sec : TwoTorus → EuclideanSpace ℝ (Fin 2),
      (∀ θbar : TwoTorus, toTwoTorus (sec θbar) = θbar) ∧ ContinuousAt sec θbar₀ := by
  let ω₀ : EuclideanSpace ℝ (Fin 2) := repTwoTorus θbar₀
  have h0_ne_neg_pi :
      (0 : AddCircle (2 * Real.pi)) ≠ ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    intro hEq
    have hnorm : ‖(0 : AddCircle (2 * Real.pi))‖ =
        ‖((-Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ := congrArg norm hEq
    have hpi_norm : ‖((-Real.pi : ℝ) : AddCircle (2 * Real.pi))‖ = Real.pi := by
      have hiff :=
        AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) (x := -Real.pi) Real.two_pi_pos.ne'
      have habs : |-Real.pi| ≤ |2 * Real.pi| / 2 := by
        rw [abs_neg, abs_of_pos Real.pi_pos, abs_of_pos Real.two_pi_pos]
        linarith
      rw [hiff.mpr habs, abs_neg, abs_of_pos Real.pi_pos]
    rw [norm_zero, hpi_norm] at hnorm
    exact Real.pi_pos.ne hnorm
  refine ⟨fun θbar ↦ WithLp.toLp 2 fun i ↦ ω₀ i +
      (AddCircle.equivIco (2 * Real.pi) (-Real.pi)
        (θbar i - (ω₀ i : AddCircle (2 * Real.pi))) : ℝ), ?_, ?_⟩
  · intro θbar
    ext i
    simp only [toTwoTorus_apply, AddCircle.coe_add, AddCircle.coe_equivIco]
    abel
  · refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i ↦ ?_)
    refine continuousAt_const.add ?_
    have hsub_zero : θbar₀ i - (ω₀ i : AddCircle (2 * Real.pi)) = 0 := by
      have hrep_i : (ω₀ i : AddCircle (2 * Real.pi)) = θbar₀ i := by
        simpa only [ω₀, toTwoTorus_apply] using
          congrArg (fun x : TwoTorus ↦ x i) (toTwoTorus_repTwoTorus θbar₀)
      rw [hrep_i, sub_self]
    have heq_contAt :
        ContinuousAt (AddCircle.equivIco (2 * Real.pi) (-Real.pi))
          (θbar₀ i - (ω₀ i : AddCircle (2 * Real.pi))) := by
      rw [hsub_zero]
      exact AddCircle.continuousAt_equivIco (2 * Real.pi) (-Real.pi) h0_ne_neg_pi
    have hsub_contAt :
        ContinuousAt (fun θbar : TwoTorus ↦ θbar i - (ω₀ i : AddCircle (2 * Real.pi))) θbar₀ :=
      ((PiLp.continuous_apply 2 _ i).continuousAt).sub continuousAt_const
    exact continuous_subtype_val.continuousAt.comp
      (ContinuousAt.comp (f := fun θbar : TwoTorus ↦ θbar i - (ω₀ i : AddCircle (2 * Real.pi)))
        heq_contAt hsub_contAt)

private lemma continuousAt_asymptoticDiscreteLift_zero
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L)
    (hG_at : ContinuousAt (Function.uncurry G) p₀)
    (hF_at : ContinuousAt (Function.uncurry F) p₀)
    (hp₀ : 0 < p₀.2 0 ∧ 0 < p₀.2 1) :
    ContinuousAt (asymptoticDiscreteLift 0 L G F) p₀ := by
  have hL_cont : Continuous L := hL_c1.continuous
  have hJ_cont : Continuous (planarJacobian L) := continuous_planarJacobian hL_c1
  have hr_ne : ∀ i : Fin 2, p₀.2 i ≠ 0 := by
    intro i
    fin_cases i
    · exact hp₀.1.ne'
    · exact hp₀.2.ne'
  refine ContinuousAt.prodMk ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i ↦ ?_)
    have hθi : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.1 i + 2 * Real.pi * ((0 : Fin 2 → ℤ) i : ℝ)) p₀ :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_fst).continuousAt.add continuousAt_const
    have hLi : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        L p.1 i / p.2 i) p₀ :=
      (((PiLp.continuous_apply 2 _ i).comp (hL_cont.comp continuous_fst)).continuousAt).div
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousAt (hr_ne i)
    have hGi : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        G p.1 p.2 i / p.2 i) p₀ :=
      (((PiLp.continuous_apply 2 _ i).continuousAt.comp hG_at)).div
        ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousAt (hr_ne i)
    exact (hθi.add hLi).add hGi
  · refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i ↦ ?_)
    have hri : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.2 i) p₀ := ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousAt
    have hJi : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        planarJacobian L p.1 i i) p₀ :=
      ((continuous_apply_apply i i).comp (hJ_cont.comp continuous_fst)).continuousAt
    have hFi : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        F p.1 p.2 i) p₀ :=
      (PiLp.continuous_apply 2 _ i).continuousAt.comp hF_at
    exact (hri.sub hJi).add hFi

/-- Continuity of `asymptoticDiscreteMap L G F` on the positive-radius open domain
`{z | 0 < z.2 0 ∧ 0 < z.2 1}` whenever `L` is `C¹`, `G` and `F` are continuous on
`{p | 0 < p.2 0 ∧ 0 < p.2 1}`, and `L`, `G`, `F` are planar `2π`-periodic. -/
theorem continuousOn_asymptoticDiscreteMap
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L)
    (hG_cont : ContinuousOn (Function.uncurry G) {p | 0 < p.2 0 ∧ 0 < p.2 1})
    (hF_cont : ContinuousOn (Function.uncurry F) {p | 0 < p.2 0 ∧ 0 < p.2 1})
    (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r)) :
    ContinuousOn (asymptoticDiscreteMap L G F) {z | 0 < z.2 0 ∧ 0 < z.2 1} := by
  have hopen_cov :
      IsOpen {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        0 < p.2 0 ∧ 0 < p.2 1} :=
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).inter
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨sec, hsec_proj, hsec_contAt⟩ := exists_continuousAt_local_section z₀.1
  have hnhds : {p | 0 < p.2 0 ∧ 0 < p.2 1} ∈ nhds (sec z₀.1, z₀.2) := hopen_cov.mem_nhds hz₀
  have hlift_at : ContinuousAt (asymptoticDiscreteLift 0 L G F) (sec z₀.1, z₀.2) :=
    continuousAt_asymptoticDiscreteLift_zero hL_c1
      (hG_cont.continuousAt hnhds) (hF_cont.continuousAt hnhds) hz₀
  have hproj_lift :
      asymptoticDiscreteMap L G F =
        fun z ↦
          (toTwoTorus (asymptoticDiscreteLift 0 L G F (sec z.1, z.2)).1,
           (asymptoticDiscreteLift 0 L G F (sec z.1, z.2)).2) := by
    ext z : 1
    conv_lhs => rw [← Prod.eta z, ← hsec_proj z.1]
    exact asymptoticDiscreteMap_toTwoTorus hL_per hG_per hF_per 0 (sec z.1) z.2
  rw [hproj_lift]
  have hpair_at :
      ContinuousAt (fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦ (sec z.1, z.2)) z₀ :=
    (ContinuousAt.comp (f := Prod.fst) hsec_contAt continuous_fst.continuousAt).prodMk
      continuous_snd.continuousAt
  have hcomp_at :
      ContinuousAt
        (fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦
          asymptoticDiscreteLift 0 L G F (sec z.1, z.2)) z₀ :=
    ContinuousAt.comp (f := fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦ (sec z.1, z.2))
      hlift_at hpair_at
  have hcomp_fst :
      ContinuousAt
        (fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦
          (asymptoticDiscreteLift 0 L G F (sec z.1, z.2)).1) z₀ :=
    ContinuousAt.comp
      (f := fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦
        asymptoticDiscreteLift 0 L G F (sec z.1, z.2))
      continuous_fst.continuousAt hcomp_at
  have hcomp_snd :
      ContinuousAt
        (fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦
          (asymptoticDiscreteLift 0 L G F (sec z.1, z.2)).2) z₀ :=
    ContinuousAt.comp
      (f := fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦
        asymptoticDiscreteLift 0 L G F (sec z.1, z.2))
      continuous_snd.continuousAt hcomp_at
  exact (ContinuousAt.comp
    (f := fun z : TwoTorus × EuclideanSpace ℝ (Fin 2) ↦
      (asymptoticDiscreteLift 0 L G F (sec z.1, z.2)).1)
    continuous_toTwoTorus.continuousAt hcomp_fst).prodMk hcomp_snd

/-- Specialization of `continuousOn_asymptoticDiscreteMap` when `Function.uncurry G` and
`Function.uncurry F` are globally continuous on `ℝ² × ℝ²`. -/
theorem continuousOn_asymptoticDiscreteMap_of_continuous
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {G F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hL_c1 : ContDiff ℝ 1 L)
    (hG_cont : Continuous (Function.uncurry G))
    (hF_cont : Continuous (Function.uncurry F))
    (hL_per : IsPlanarTwoPiPeriodic L)
    (hG_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ G θ r))
    (hF_per : ∀ r, IsPlanarTwoPiPeriodic (fun θ ↦ F θ r)) :
    ContinuousOn (asymptoticDiscreteMap L G F) {z | 0 < z.2 0 ∧ 0 < z.2 1} :=
  continuousOn_asymptoticDiscreteMap hL_c1 hG_cont.continuousOn hF_cont.continuousOn
    hL_per hG_per hF_per

/-! ### 3. Wedge sets `torusWedge` and `coveringWedge` -/

/-- The radial-angular torus wedge `E_{R, Θ, λ, η} ⊆ TwoTorus × ℝ²` centered at `ωbar : TwoTorus`.
-/
def torusWedge (ωbar : TwoTorus) (R Θ lam η : ℝ) : Set (TwoTorus × EuclideanSpace ℝ (Fin 2)) :=
  {z | R ≤ z.2 0 ∧ R ≤ z.2 1 ∧ lam - η ≤ z.2 0 / z.2 1 ∧
    z.2 0 / z.2 1 ≤ lam + η ∧ ‖z.1 - ωbar‖ ≤ Θ}

/-- The flat covering wedge in `ℝ² × ℝ²` centered at `ω : ℝ²`. -/
def coveringWedge (ω : EuclideanSpace ℝ (Fin 2)) (R Θ lam η : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  {p | R ≤ p.2 0 ∧ R ≤ p.2 1 ∧ lam - η ≤ p.2 0 / p.2 1 ∧
    p.2 0 / p.2 1 ≤ lam + η ∧ ‖p.1 - ω‖ ≤ Θ}

/-- Definitional expansion of `torusWedge`. -/
theorem torusWedge_def (ωbar : TwoTorus) (R Θ lam η : ℝ) :
    torusWedge ωbar R Θ lam η =
      {z | R ≤ z.2 0 ∧ R ≤ z.2 1 ∧ lam - η ≤ z.2 0 / z.2 1 ∧
        z.2 0 / z.2 1 ≤ lam + η ∧ ‖z.1 - ωbar‖ ≤ Θ} := by
  rfl

/-- Definitional expansion of `coveringWedge`. -/
theorem coveringWedge_def (ω : EuclideanSpace ℝ (Fin 2)) (R Θ lam η : ℝ) :
    coveringWedge ω R Θ lam η =
      {p | R ≤ p.2 0 ∧ R ≤ p.2 1 ∧ lam - η ≤ p.2 0 / p.2 1 ∧
        p.2 0 / p.2 1 ≤ lam + η ∧ ‖p.1 - ω‖ ≤ Θ} := by
  rfl

@[simp, grind =]
theorem mem_torusWedge_iff {ωbar : TwoTorus} {R Θ lam η : ℝ}
    {z : TwoTorus × EuclideanSpace ℝ (Fin 2)} :
    z ∈ torusWedge ωbar R Θ lam η ↔
      R ≤ z.2 0 ∧ R ≤ z.2 1 ∧ lam - η ≤ z.2 0 / z.2 1 ∧
        z.2 0 / z.2 1 ≤ lam + η ∧ ‖z.1 - ωbar‖ ≤ Θ := by
  rfl

@[simp, grind =]
theorem mem_coveringWedge_iff {ω : EuclideanSpace ℝ (Fin 2)} {R Θ lam η : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} :
    p ∈ coveringWedge ω R Θ lam η ↔
      R ≤ p.2 0 ∧ R ≤ p.2 1 ∧ lam - η ≤ p.2 0 / p.2 1 ∧
        p.2 0 / p.2 1 ≤ lam + η ∧ ‖p.1 - ω‖ ≤ Θ := by
  rfl

/-- Antitonicity of `torusWedge` with respect to the radial threshold `R`. -/
theorem torusWedge_anti_left {ωbar : TwoTorus} {R R' Θ lam η : ℝ} (hR : R ≤ R') :
    torusWedge ωbar R' Θ lam η ⊆ torusWedge ωbar R Θ lam η := by
  intro z hz
  simp only [mem_torusWedge_iff] at hz ⊢
  exact ⟨hR.trans hz.1, hR.trans hz.2.1, hz.2.2⟩

/-- The covering wedge `coveringWedge ω R Θ lam η` is nonempty whenever `0 < R`, `0 ≤ Θ`,
`0 < lam`, and `0 ≤ η`. -/
theorem coveringWedge_nonempty (ω : EuclideanSpace ℝ (Fin 2)) {R Θ lam η : ℝ}
    (hR : 0 < R) (hΘ : 0 ≤ Θ) (hlam : 0 < lam) (hη : 0 ≤ η) :
    (coveringWedge ω R Θ lam η).Nonempty := by
  let s : ℝ := max R (R / lam)
  have hs_pos : 0 < s := lt_max_of_lt_left hR
  let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then lam * s else s
  refine ⟨(ω, r), ?_⟩
  rw [mem_coveringWedge_iff]
  have hr0 : r 0 = lam * s := rfl
  have hr1 : r 1 = s := rfl
  have hdiv : r 0 / r 1 = lam := by
    rw [hr0, hr1, mul_div_cancel_right₀ lam hs_pos.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hr0]
    have hle : R / lam ≤ s := le_max_right R (R / lam)
    calc
      R = lam * (R / lam) := (mul_div_cancel₀ R hlam.ne').symm
      _ ≤ lam * s := mul_le_mul_of_nonneg_left hle hlam.le
  · rw [hr1]
    exact le_max_left R (R / lam)
  · rw [hdiv]
    linarith
  · rw [hdiv]
    linarith
  · simp [hΘ]

/-- The torus wedge `torusWedge ωbar R Θ lam η` is nonempty whenever `0 < R`, `0 ≤ Θ`, `0 < lam`,
and `0 ≤ η`. -/
theorem torusWedge_nonempty (ωbar : TwoTorus) {R Θ lam η : ℝ}
    (hR : 0 < R) (hΘ : 0 ≤ Θ) (hlam : 0 < lam) (hη : 0 ≤ η) :
    (torusWedge ωbar R Θ lam η).Nonempty := by
  obtain ⟨p, hp⟩ := coveringWedge_nonempty 0 hR hΘ hlam hη
  refine ⟨(ωbar, p.2), ?_⟩
  rw [mem_coveringWedge_iff] at hp
  rw [mem_torusWedge_iff]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by simp [hΘ]⟩

/-- Projecting the first coordinate via `toTwoTorus` maps `coveringWedge ω R Θ lam η` onto
`torusWedge (toTwoTorus ω) R Θ lam η`. -/
theorem image_coveringWedge_eq_torusWedge
    (ω : EuclideanSpace ℝ (Fin 2)) (R Θ lam η : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (toTwoTorus p.1, p.2)) ''
      coveringWedge ω R Θ lam η =
      torusWedge (toTwoTorus ω) R Θ lam η := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_coveringWedge_iff] at hp
    rw [mem_torusWedge_iff]
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      (norm_toTwoTorus_sub_le p.1 ω).trans hp.2.2.2.2⟩
  · intro hz
    rw [mem_torusWedge_iff] at hz
    obtain ⟨θ, hθ_proj, _, hθ_norm⟩ := exists_lift_toTwoTorus_norm_eq z.1 ω
    refine ⟨(θ, z.2), ?_, Prod.ext hθ_proj rfl⟩
    rw [mem_coveringWedge_iff]
    exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hθ_norm.trans_le hz.2.2.2.2⟩


end Papers.arxiv_2103_06699

end
